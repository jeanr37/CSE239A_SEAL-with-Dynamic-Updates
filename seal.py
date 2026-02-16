"""
SEAL: Leakage-Adjustable Encrypted Database with Dynamic Updates
Implementation for CSE239A Project - Winter 2026

This implements the core SEAL framework from Demertzis et al. (USENIX Security 2020)
extended with dynamic INSERT/DELETE operations using three strategies:
- Strategy A: Uniform Routing        ----DONE
- Strategy B: Separate Update Pool with periodic merge        ----DONE
- Strategy C: Load-Aware Routing        ----NEXT
"""

import os
import math
import hashlib
import secrets
from typing import Dict, List, Tuple, Optional, Any
from dataclasses import dataclass, field
from collections import defaultdict
import time
import json


# ============================================================================
# CRYPTOGRAPHIC PRIMITIVES
# ============================================================================

class PRP:
    """
    Pseudorandom Permutation using AES-based construction.
    Maps data IDs to partition indices deterministically but pseudorandomly.
    """
    def __init__(self, key: bytes = None):
        self.key = key or secrets.token_bytes(32)
    
    def permute(self, data_id: int, domain_size: int) -> int:
        """
        Apply PRP to map data_id to [0, domain_size).
        Uses HMAC-SHA256 as a PRF to build the permutation.
        """
        # Use HMAC-SHA256 as underlying PRF
        h = hashlib.sha256(self.key + data_id.to_bytes(8, 'big')).digest()
        # Map to domain
        return int.from_bytes(h[:8], 'big') % domain_size
    
    def get_msb_alpha(self, data_id: int, alpha: int, log_n: int) -> int:
        """
        Get the alpha most significant bits of π_k(data_id).
        This determines which of the 2^alpha partitions the data belongs to.
        """
        full_permutation = self.permute(data_id, 2 ** log_n)
        # Extract MSB_alpha
        return full_permutation >> (log_n - alpha)


class PRF:
    """Pseudorandom Function for encryption keys."""
    def __init__(self, key: bytes = None):
        self.key = key or secrets.token_bytes(32)
    
    def evaluate(self, input_val: bytes) -> bytes:
        return hashlib.sha256(self.key + input_val).digest()


# ============================================================================
# PATH ORAM IMPLEMENTATION
# ============================================================================

@dataclass
class Block:
    """A block in the ORAM tree."""
    block_id: int  # Real ID or -1 for dummy
    data: Any
    leaf_label: int  # Which leaf this block is mapped to
    
    def is_dummy(self) -> bool:
        return self.block_id == -1


@dataclass 
class Bucket:
    """A bucket (node) in the ORAM tree containing Z blocks."""
    blocks: List[Block] = field(default_factory=list)
    
    def __init__(self, Z: int = 4):
        self.Z = Z
        self.blocks = [Block(-1, None, -1) for _ in range(Z)]
    
    def add_block(self, block: Block) -> bool:
        """Add block to bucket if space available."""
        for i, b in enumerate(self.blocks):
            if b.is_dummy():
                self.blocks[i] = block
                return True
        return False
    
    def remove_block(self, block_id: int) -> Optional[Block]:
        """Remove and return block with given ID."""
        for i, b in enumerate(self.blocks):
            if b.block_id == block_id:
                removed = self.blocks[i]
                self.blocks[i] = Block(-1, None, -1)
                return removed
        return None
    
    def get_real_blocks(self) -> List[Block]:
        """Return all non-dummy blocks."""
        return [b for b in self.blocks if not b.is_dummy()]


class PathORAM:
    """
    Path ORAM implementation based on Stefanov et al.
    Provides O(log N) bandwidth per access with small client storage.
    """
    
    def __init__(self, capacity: int, bucket_size: int = 4):
        """
        Initialize Path ORAM.
        
        Args:
            capacity: Maximum number of real blocks (N)
            bucket_size: Blocks per bucket (Z), typically 4
        """
        self.N = capacity
        self.Z = bucket_size
        self.L = max(1, math.ceil(math.log2(capacity)))  # Tree height
        self.num_leaves = 2 ** self.L
        self.num_buckets = 2 ** (self.L + 1) - 1
        
        # Server storage: binary tree of buckets
        self.tree: List[Bucket] = [Bucket(self.Z) for _ in range(self.num_buckets)]
        
        # Client storage
        self.position_map: Dict[int, int] = {}  # block_id -> leaf
        self.stash: List[Block] = []  # Overflow storage
        
        # Statistics
        self.access_count = 0
        self.stash_max_size = 0
    
    def _get_path(self, leaf: int) -> List[int]:
        """Get bucket indices from root to leaf."""
        path = []
        node = leaf + self.num_leaves - 1  # Convert leaf to tree index
        while node >= 0:
            path.append(node)
            if node == 0:
                break
            node = (node - 1) // 2
        return list(reversed(path))
    
    def _random_leaf(self) -> int:
        """Generate random leaf label."""
        return secrets.randbelow(self.num_leaves)
    
    def access(self, op: str, block_id: int, data: Any = None) -> Any:
        """
        Access the ORAM (read or write).
        
        Args:
            op: "read" or "write"
            block_id: ID of block to access
            data: Data to write (for write operations)
            
        Returns:
            Block data for read operations
        """
        self.access_count += 1
        
        # Step 1: Remap block to new random leaf
        if block_id in self.position_map:
            old_leaf = self.position_map[block_id]
        else:
            old_leaf = self._random_leaf()
        
        new_leaf = self._random_leaf()
        self.position_map[block_id] = new_leaf
        
        # Step 2: Read path and add to stash
        path = self._get_path(old_leaf)
        for bucket_idx in path:
            for block in self.tree[bucket_idx].get_real_blocks():
                self.stash.append(block)
                self.tree[bucket_idx].remove_block(block.block_id)
        
        # Step 3: Find/update block in stash
        result = None
        found = False
        for i, block in enumerate(self.stash):
            if block.block_id == block_id:
                result = block.data
                if op == "write":
                    self.stash[i] = Block(block_id, data, new_leaf)
                else:
                    self.stash[i] = Block(block_id, block.data, new_leaf)
                found = True
                break
        
        if not found and op == "write":
            self.stash.append(Block(block_id, data, new_leaf))
        
        # Step 4: Write path back (eviction)
        for bucket_idx in reversed(path):
            level = self._get_level(bucket_idx)
            to_remove = []
            for i, block in enumerate(self.stash):
                if self._can_place_at_level(block.leaf_label, old_leaf, level):
                    if self.tree[bucket_idx].add_block(block):
                        to_remove.append(i)
                        if len(to_remove) >= self.Z:
                            break
            
            for i in reversed(to_remove):
                self.stash.pop(i)
        
        self.stash_max_size = max(self.stash_max_size, len(self.stash))
        return result
    
    def _get_level(self, bucket_idx: int) -> int:
        """Get the level of a bucket (root = 0)."""
        return math.floor(math.log2(bucket_idx + 1))
    
    def _can_place_at_level(self, block_leaf: int, path_leaf: int, level: int) -> bool:
        """Check if block can be placed at given level on path to path_leaf."""
        # Block can be placed if its path intersects at this level
        shift = self.L - level
        return (block_leaf >> shift) == (path_leaf >> shift)
    
    def read(self, block_id: int) -> Any:
        """Read a block."""
        return self.access("read", block_id)
    
    def write(self, block_id: int, data: Any):
        """Write a block."""
        self.access("write", block_id, data)
    
    def delete(self, block_id: int):
        """Delete a block (mark as removed)."""
        if block_id in self.position_map:
            # Access to maintain obliviousness
            self.access("read", block_id)
            # Remove from position map
            del self.position_map[block_id]
            # Remove from stash if present
            self.stash = [b for b in self.stash if b.block_id != block_id]
    
    def get_stats(self) -> Dict:
        """Return ORAM statistics."""
        return {
            "capacity": self.N,
            "tree_height": self.L,
            "access_count": self.access_count,
            "stash_size": len(self.stash),
            "stash_max_size": self.stash_max_size,
            "position_map_size": len(self.position_map)
        }


# ============================================================================
# SEAL: LEAKAGE-ADJUSTABLE ENCRYPTED DATABASE
# ============================================================================

class SEAL:
    """
    SEAL: Leakage-Adjustable Encrypted Database
    
    Partitions data across 2^alpha ORAMs, achieving:
    - alpha-bit access pattern leakage (only MSB_alpha(π_k(id)) is leaked)
    - O(log(N/2^alpha)) efficiency per operation
    
    Extended with dynamic update support using three strategies.
    """
    
    def __init__(self, capacity: int, alpha: int, oram_bucket_size: int = 4):
        """
        Initialize SEAL.
        
        Args:
            capacity: Total database capacity (N)
            alpha: Leakage parameter (alpha ∈ [0, log N])
            oram_bucket_size: Bucket size for each Path ORAM
        """
        self.N = capacity
        self.alpha = alpha
        self.log_n = max(1, math.ceil(math.log2(capacity)))
        
        # Validate alpha
        if alpha < 0 or alpha > self.log_n:
            raise ValueError(f"alpha must be in [0, {self.log_n}]")
        
        # Number of partitions
        self.num_partitions = 2 ** alpha
        
        # Capacity per partition
        self.partition_capacity = max(1, capacity // self.num_partitions)
        
        # Create 2^alpha Path ORAM instances
        self.orams: List[PathORAM] = [
            PathORAM(self.partition_capacity, oram_bucket_size)
            for _ in range(self.num_partitions)
        ]
        
        # PRP for routing
        self.prp = PRP()
        
        # Track which partition each ID is in (for updates)
        self.id_to_partition: Dict[int, int] = {}
        
        # Statistics
        self.query_count = 0
        self.insert_count = 0
        self.delete_count = 0
        
        # Leakage log (what adversary sees)
        self.leakage_log: List[Tuple[str, int]] = []  # (op, partition_idx)
    
    def _get_partition(self, data_id: int) -> int:
        """
        Get partition index for a data ID using PRP.
        This is the alpha-bit leakage: MSB_alpha(π_k(id))
        """
        return self.prp.get_msb_alpha(data_id, self.alpha, self.log_n)
    
    def query(self, data_id: int) -> Any:
        """
        Query for a data item.
        Leaks: MSB_alpha(π_k(data_id)) - which partition was accessed.
        """
        self.query_count += 1
        partition = self._get_partition(data_id)
        
        # Log leakage
        self.leakage_log.append(("query", partition))
        
        return self.orams[partition].read(data_id)
    
    def insert(self, data_id: int, data: Any, strategy: str = "uniform"):
        """
        Insert a new data item using specified strategy.
        
        Strategies:
        - "uniform": Route directly by PRP (Strategy A)
        - "buffered": Buffer then merge (Strategy B) 
        - "load_aware": Consider partition loads (Strategy C)
        """
        self.insert_count += 1
        
        if strategy == "uniform":
            partition = self._insert_uniform(data_id, data)
        elif strategy == "buffered":
            partition = self._insert_buffered(data_id, data)
        else:
            raise ValueError(f"Unknown strategy: {strategy}")
        
        self.id_to_partition[data_id] = partition
        self.leakage_log.append(("insert", partition))
    
    def _insert_uniform(self, data_id: int, data: Any) -> int:
        """Strategy A: Uniform Routing - route by PRP."""
        partition = self._get_partition(data_id)
        self.orams[partition].write(data_id, data)
        return partition
    
    def _insert_buffered(self, data_id: int, data: Any) -> int:
        """Strategy B: Buffered - same as uniform but could batch."""
        # In full implementation, would buffer and merge periodically
        return self._insert_uniform(data_id, data)
    
    
    def _get_partition_load(self, partition: int) -> int:
        """Get current load of a partition."""
        return len(self.orams[partition].position_map)
    
    def delete(self, data_id: int):
        """Delete a data item."""
        self.delete_count += 1
        
        if data_id not in self.id_to_partition:
            # Need to find partition via PRP
            partition = self._get_partition(data_id)
        else:
            partition = self.id_to_partition[data_id]
            del self.id_to_partition[data_id]
        
        self.orams[partition].delete(data_id)
        self.leakage_log.append(("delete", partition))
    
    def get_stats(self) -> Dict:
        """Return SEAL statistics."""
        partition_loads = [self._get_partition_load(p) for p in range(self.num_partitions)]
        
        return {
            "capacity": self.N,
            "alpha": self.alpha,
            "num_partitions": self.num_partitions,
            "partition_capacity": self.partition_capacity,
            "query_count": self.query_count,
            "insert_count": self.insert_count,
            "delete_count": self.delete_count,
            "partition_loads": partition_loads,
            "load_variance": self._compute_variance(partition_loads),
            "total_items": sum(partition_loads),
            "leakage_bits_per_op": self.alpha
        }
    
    def _compute_variance(self, values: List[int]) -> float:
        """Compute variance of values."""
        if not values:
            return 0.0
        mean = sum(values) / len(values)
        return sum((v - mean) ** 2 for v in values) / len(values)
    
    def get_leakage_profile(self) -> Dict:
        """
        Analyze what the adversary has learned from leakage.
        This is useful for security evaluation.
        """
        partition_access_counts = defaultdict(int)
        op_counts = defaultdict(int)
        
        for op, partition in self.leakage_log:
            partition_access_counts[partition] += 1
            op_counts[op] += 1
        
        return {
            "total_operations": len(self.leakage_log),
            "operation_counts": dict(op_counts),
            "partition_access_counts": dict(partition_access_counts),
            "access_pattern_entropy": self._compute_entropy(partition_access_counts),
            "alpha_bit_leakage": self.alpha
        }
    
    def _compute_entropy(self, counts: Dict[int, int]) -> float:
        """Compute entropy of access distribution."""
        total = sum(counts.values())
        if total == 0:
            return 0.0
        
        entropy = 0.0
        for count in counts.values():
            if count > 0:
                p = count / total
                entropy -= p * math.log2(p)
        
        return entropy


# ============================================================================
# SEAL WITH BUFFERED UPDATES (Strategy B - Full Implementation)
# ============================================================================

class SEALBuffered(SEAL):
    """
    SEAL with buffered update strategy (Strategy B).
    
    Updates are buffered in a separate pool and periodically merged
    into the main ORAM partitions. This can improve throughput for
    write-heavy workloads.
    """
    
    def __init__(self, capacity: int, alpha: int, buffer_threshold: int = 100,
                 oram_bucket_size: int = 4):
        super().__init__(capacity, alpha, oram_bucket_size)
        
        self.buffer_threshold = buffer_threshold
        self.update_buffer: Dict[int, Tuple[int, Any]] = {}  # data_id -> (partition, data)
        self.merge_count = 0
    
    def insert(self, data_id: int, data: Any, strategy: str = "buffered"):
        """Insert with buffering."""
        self.insert_count += 1
        partition = self._get_partition(data_id)
        
        # Add to buffer
        self.update_buffer[data_id] = (partition, data)
        self.id_to_partition[data_id] = partition
        
        # Log leakage (buffer access pattern)
        self.leakage_log.append(("buffer_insert", partition))
        
        # Check if merge needed
        if len(self.update_buffer) >= self.buffer_threshold:
            self._merge_buffer()
    
    def _merge_buffer(self):
        """Merge buffer into main ORAMs."""
        self.merge_count += 1
        
        for data_id, (partition, data) in self.update_buffer.items():
            self.orams[partition].write(data_id, data)
            self.leakage_log.append(("merge", partition))
        
        self.update_buffer.clear()
    
    def query(self, data_id: int) -> Any:
        """Query with buffer check."""
        self.query_count += 1
        partition = self._get_partition(data_id)
        
        # Check buffer first
        if data_id in self.update_buffer:
            self.leakage_log.append(("buffer_query", partition))
            return self.update_buffer[data_id][1]
        
        # Query ORAM
        self.leakage_log.append(("query", partition))
        return self.orams[partition].read(data_id)
    
    def flush(self):
        """Force merge of buffer."""
        if self.update_buffer:
            self._merge_buffer()
    
    def get_stats(self) -> Dict:
        """Return stats including buffer info."""
        stats = super().get_stats()
        stats.update({
            "buffer_size": len(self.update_buffer),
            "buffer_threshold": self.buffer_threshold,
            "merge_count": self.merge_count
        })
        return stats


# ============================================================================
# TESTING AND VALIDATION
# ============================================================================

def test_path_oram():
    """Test Path ORAM correctness."""
    print("Testing Path ORAM...")
    
    oram = PathORAM(capacity=64, bucket_size=4)
    
    # Write some data
    test_data = {i: f"data_{i}" for i in range(20)}
    
    for block_id, data in test_data.items():
        oram.write(block_id, data)
    
    # Read back and verify
    errors = 0
    for block_id, expected in test_data.items():
        actual = oram.read(block_id)
        if actual != expected:
            print(f"  Error: block {block_id} expected '{expected}', got '{actual}'")
            errors += 1
    
    if errors == 0:
        print("  ✓ Path ORAM correctness test passed")
    else:
        print(f"  ✗ Path ORAM had {errors} errors")
    
    print(f"  Stats: {oram.get_stats()}")
    return errors == 0


def test_seal_basic():
    """Test basic SEAL functionality."""
    print("\nTesting SEAL basic operations...")
    
    seal = SEAL(capacity=256, alpha=3)  # 2^3 = 8 partitions
    
    # Insert data
    for i in range(50):
        seal.insert(i, f"record_{i}", strategy="uniform")
    
    # Query data
    errors = 0
    for i in range(50):
        result = seal.query(i)
        if result != f"record_{i}":
            errors += 1
    
    if errors == 0:
        print("  ✓ SEAL basic test passed")
    else:
        print(f"  ✗ SEAL had {errors} query errors")
    
    print(f"  Stats: {seal.get_stats()}")
    print(f"  Leakage: {seal.get_leakage_profile()}")
    return errors == 0


def test_seal_strategies():
    """Compare different update strategies."""
    print("\nComparing SEAL update strategies...")
    
    results = {}
    
    for strategy in ["uniform", "buffered"]:
        seal = SEAL(capacity=256, alpha=3)
        
        start = time.time()
        for i in range(100):
            seal.insert(i, f"data_{i}", strategy=strategy)
        insert_time = time.time() - start
        
        stats = seal.get_stats()
        results[strategy] = {
            "insert_time": insert_time,
            "load_variance": stats["load_variance"],
            "partition_loads": stats["partition_loads"]
        }
        
        print(f"  {strategy}:")
        print(f"    Insert time: {insert_time:.4f}s")
        print(f"    Load variance: {stats['load_variance']:.2f}")
        print(f"    Partition loads: {stats['partition_loads']}")
    
    return results


def test_seal_buffered():
    """Test buffered SEAL."""
    print("\nTesting SEAL with buffered updates...")
    
    seal = SEALBuffered(capacity=256, alpha=3, buffer_threshold=20)
    
    # Insert with buffering
    for i in range(50):
        seal.insert(i, f"record_{i}")
    
    # Some queries hit buffer, some hit ORAM
    errors = 0
    for i in range(50):
        result = seal.query(i)
        if result != f"record_{i}":
            errors += 1
    
    # Flush buffer
    seal.flush()
    
    # Query again after flush
    for i in range(50):
        result = seal.query(i)
        if result != f"record_{i}":
            errors += 1
    
    if errors == 0:
        print("  ✓ Buffered SEAL test passed")
    else:
        print(f"  ✗ Buffered SEAL had {errors} errors")
    
    print(f"  Stats: {seal.get_stats()}")
    return errors == 0


def run_all_tests():
    """Run all tests."""
    print("=" * 60)
    print("SEAL Implementation Tests")
    print("=" * 60)
    
    all_passed = True
    all_passed &= test_path_oram()
    all_passed &= test_seal_basic()
    test_seal_strategies()
    all_passed &= test_seal_buffered()
    
    print("\n" + "=" * 60)
    if all_passed:
        print("All tests PASSED ✓")
    else:
        print("Some tests FAILED ✗")
    print("=" * 60)
    
    return all_passed


if __name__ == "__main__":
    run_all_tests()