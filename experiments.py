"""
Experimental Evaluation Framework for SEAL with Dynamic Updates
CSE239A Project - Winter 2026

This implements the experimental methodology from the project proposal:
- Experiment 1: Throughput vs Update Percentage ---- DONE
- Experiment 2: Security Analysis (Leakage under composition) ---  NEXT
- Experiment 3: Load Balance Analysis --- NEXT
"""

import time
import random
import math
import json
from collections import defaultdict
from typing import Dict, List, Tuple, Any
import statistics

from full_seal import SEAL, SEALBuffered, PathORAM


# ============================================================================
# EXPERIMENT 1: THROUGHPUT VS UPDATE PERCENTAGE
# ============================================================================

def experiment1_throughput(
    capacity: int = 1024,
    alpha: int = 3,
    num_operations: int = 1000,
    update_percentages: List[int] = None,
    strategies: List[str] = None,
    trials: int = 3
) -> Dict:
    """
    Experiment 1: Measure throughput across different update percentages.
    
    Evaluates how update frequency affects throughput for each strategy.
    
    Args:
        capacity: Database capacity (N)
        alpha: Leakage parameter
        num_operations: Total operations per trial
        update_percentages: List of update percentages to test [0, 20, 40, 60, 80, 100]
        strategies: List of strategies to test
        trials: Number of trials for averaging
    
    Returns:
        Results dictionary with throughput data
    """
    if update_percentages is None:
        update_percentages = [0, 20, 40, 60, 80, 100]
    
    if strategies is None:
        strategies = ["uniform", "buffered"]
    
    results = {
        "experiment": "throughput_vs_update_percentage",
        "parameters": {
            "capacity": capacity,
            "alpha": alpha,
            "num_partitions": 2 ** alpha,
            "num_operations": num_operations,
            "trials": trials
        },
        "data": []
    }
    
    print("=" * 60)
    print("Experiment 1: Throughput vs Update Percentage")
    print("=" * 60)
    print(f"Parameters: N={capacity}, α={alpha}, ops={num_operations}")
    print()
    
    # Pre-populate database with initial data
    initial_size = capacity // 4
    
    for update_pct in update_percentages:
        print(f"\nUpdate Percentage: {update_pct}%")
        print("-" * 40)
        
        for strategy in strategies:
            throughputs = []
            latencies = []
            
            for trial in range(trials):
                # Initialize SEAL
                # seal = SEAL(capacity, alpha)
                # Initialize SEAL
                if strategy == "buffered":
                    seal = SEALBuffered(capacity, alpha, buffer_threshold=50)
                else:
                    seal = SEAL(capacity, alpha)
                
                # Pre-populate
                for i in range(initial_size):
                    seal.insert(i, f"initial_data_{i}", strategy=strategy)
                
                # Generate workload
                num_updates = int(num_operations * update_pct / 100)
                num_queries = num_operations - num_updates
                
                # Create operation sequence
                operations = []
                next_id = initial_size
                
                for _ in range(num_updates):
                    if random.random() < 0.7:  # 70% inserts, 30% deletes
                        operations.append(("insert", next_id, f"new_data_{next_id}"))
                        next_id += 1
                    else:
                        # Delete random existing ID
                        if seal.id_to_partition:
                            del_id = random.choice(list(seal.id_to_partition.keys()))
                            operations.append(("delete", del_id, None))
                
                for _ in range(num_queries):
                    if seal.id_to_partition:
                        query_id = random.choice(list(seal.id_to_partition.keys()))
                        operations.append(("query", query_id, None))
                
                random.shuffle(operations)
                
                # Execute and time
                start_time = time.time()
                op_latencies = []
                
                for op_type, data_id, data in operations:
                    op_start = time.time()
                    
                    if op_type == "insert":
                        seal.insert(data_id, data, strategy=strategy)
                    elif op_type == "delete":
                        seal.delete(data_id)
                    elif op_type == "query":
                        seal.query(data_id)
                    
                    op_latencies.append(time.time() - op_start)
                
                total_time = time.time() - start_time
                throughput = num_operations / total_time
                throughputs.append(throughput)
                latencies.extend(op_latencies)
            
            avg_throughput = statistics.mean(throughputs)
            std_throughput = statistics.stdev(throughputs) if len(throughputs) > 1 else 0
            avg_latency = statistics.mean(latencies) * 1000  # Convert to ms
            p99_latency = sorted(latencies)[int(len(latencies) * 0.99)] * 1000
            
            print(f"  {strategy:12s}: {avg_throughput:8.1f} ops/s (±{std_throughput:.1f}), "
                  f"avg latency: {avg_latency:.3f}ms, p99: {p99_latency:.3f}ms")
            
            results["data"].append({
                "update_percentage": update_pct,
                "strategy": strategy,
                "avg_throughput": avg_throughput,
                "std_throughput": std_throughput,
                "avg_latency_ms": avg_latency,
                "p99_latency_ms": p99_latency
            })
    
    return results


# ============================================================================
# CHI-SQUARED TEST FOR UNIFORM DISTRIBUTION
# ============================================================================

def chi_squared_uniformity_test(
    capacity: int = 1024,
    alpha: int = 3,
    num_inserts: int = 1000,
    trials: int = 5
) -> Dict:
    """
    Statistical test to verify PRP-based routing produces uniform distribution.
    
    This validates the security claim that MSB_α(π_k(id)) distributes
    uniformly across partitions.
    """
    from scipy import stats as scipy_stats
    
    results = {
        "test": "chi_squared_uniformity",
        "parameters": {
            "capacity": capacity,
            "alpha": alpha,
            "num_partitions": 2 ** alpha,
            "num_inserts": num_inserts,
            "trials": trials
        },
        "data": []
    }
    
    print("\n" + "=" * 60)
    print("Chi-Squared Uniformity Test")
    print("=" * 60)
    
    significance_level = 0.05
    degrees_of_freedom = 2 ** alpha - 1
    critical_value = scipy_stats.chi2.ppf(1 - significance_level, degrees_of_freedom)
    
    print(f"H0: Partition assignments are uniformly distributed")
    print(f"Critical χ² value (α=0.05, df={degrees_of_freedom}): {critical_value:.2f}")
    print()
    
    passed_count = 0
    
    for trial in range(trials):
        seal = SEAL(capacity, alpha)
        
        # Insert many items
        for i in range(num_inserts):
            seal.insert(i, f"data_{i}", strategy="uniform")
        
        # Get partition distribution
        loads = seal.get_stats()["partition_loads"]
        expected = num_inserts / seal.num_partitions
        
        # Compute chi-squared statistic
        chi_sq = sum((obs - expected) ** 2 / expected for obs in loads)
        
        # P-value
        p_value = 1 - scipy_stats.chi2.cdf(chi_sq, degrees_of_freedom)
        
        passed = chi_sq < critical_value
        if passed:
            passed_count += 1
        
        print(f"  Trial {trial + 1}: χ²={chi_sq:.2f}, p={p_value:.4f}, "
              f"{'PASS' if passed else 'FAIL'}")
        
        results["data"].append({
            "trial": trial + 1,
            "chi_squared": chi_sq,
            "p_value": p_value,
            "passed": passed,
            "partition_loads": loads
        })
    
    print(f"\nPassed: {passed_count}/{trials} trials")
    results["summary"] = {
        "passed_count": passed_count,
        "total_trials": trials,
        "pass_rate": passed_count / trials
    }
    
    return results


# ============================================================================
# GENERATE EXPERIMENT REPORT
# ============================================================================

def generate_report(results: List[Dict], output_file: str = "experiment_results.json"):
    """Save all experiment results to JSON."""
    with open(output_file, 'w') as f:
        json.dump(results, f, indent=2)
    print(f"\nResults saved to {output_file}")


def run_all_experiments(quick: bool = True):
    """
    Run all experiments.
    
    Args:
        quick: If True, use reduced parameters for faster testing
    """
    print("\n" + "=" * 70)
    print("SEAL DYNAMIC UPDATE EXPERIMENTS")
    print("CSE239A Project - Winter 2026")
    print("=" * 70)
    
    if quick:
        # Quick mode for testing
        params = {
            "capacity": 256,
            "num_operations": 200,
            "trials": 2
        }
        print("\n[Running in QUICK mode - reduced parameters]")
    else:
        # Full experiment parameters
        params = {
            "capacity": 1024,
            "num_operations": 1000,
            "trials": 5
        }
        print("\n[Running FULL experiments]")
    
    all_results = []
    
    # Experiment 1: Throughput
    exp1 = experiment1_throughput(
        capacity=params["capacity"],
        alpha=3,
        num_operations=params["num_operations"],
        trials=params["trials"]
    )
    all_results.append(exp1)
    
    # Save results
    generate_report(all_results)
    
    return all_results


if __name__ == "__main__":
    import sys
    
    quick_mode = "--full" not in sys.argv
    run_all_experiments(quick=quick_mode)