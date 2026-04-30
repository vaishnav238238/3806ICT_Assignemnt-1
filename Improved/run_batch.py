

import sys
import time
import argparse
import csv
import signal
from parser import parse_file
from improved import check

# ─────────────────────────────────────────────────────────────────────────────
# Timeout helper (Unix only; falls back gracefully on Windows)
# ─────────────────────────────────────────────────────────────────────────────

class TimeoutError(Exception): pass

def _timeout_handler(signum, frame):
    raise TimeoutError()

def prove_with_timeout(gamma, delta, max_depth, timeout_secs):
    """
    Run check(gamma, delta) with a wall-clock timeout.
    Returns (result, elapsed_seconds, timed_out).
    """
    # Try SIGALRM (Unix/macOS)
    use_signal = hasattr(signal, 'SIGALRM')

    if use_signal:
        signal.signal(signal.SIGALRM, _timeout_handler)
        signal.alarm(timeout_secs)

    t0 = time.perf_counter()
    timed_out = False
    result    = None
    try:
        result = check(gamma, delta, max_depth=max_depth)
    except TimeoutError:
        timed_out = True
    finally:
        if use_signal:
            signal.alarm(0)
    elapsed = time.perf_counter() - t0

    # Windows fallback: no SIGALRM, just run without hard timeout
    # (depth limit still prevents infinite loops)
    return result, elapsed, timed_out


# ─────────────────────────────────────────────────────────────────────────────
# Main batch runner
# ─────────────────────────────────────────────────────────────────────────────

def run_batch(dataset_path, max_depth=30, timeout_secs=10, output_csv=None, verbose=False):
    print(f"\n{'='*65}")
    print(f"  Algorithm 2 — Improved version  |  Batch Mode")
    print(f"{'='*65}")
    print(f"  Dataset  : {dataset_path}")
    print(f"  Max depth: {max_depth}")
    print(f"  Timeout  : {timeout_secs}s per formula")
    print(f"{'='*65}\n")

    # ── Parse all sequents ────────────────────────────────────────────────────
    try:
        sequents = parse_file(dataset_path)
    except FileNotFoundError:
        print(f"ERROR: File not found: {dataset_path}")
        sys.exit(1)
    except SyntaxError as e:
        print(f"PARSE ERROR: {e}")
        sys.exit(1)

    if not sequents:
        print("No sequents found in file.")
        return

    print(f"Loaded {len(sequents)} sequent(s)\n")

    # ── Column widths for pretty table ────────────────────────────────────────
    col_w = min(60, max(len(s['raw']) for s in sequents) + 2)
    header = f"{'#':>4}  {'Sequent':<{col_w}}  {'Result':<8}  {'Time':>8}  {'Status'}"
    print(header)
    print('-' * len(header))

    rows    = []
    n_true  = 0
    n_false = 0
    n_timeout = 0
    total_time = 0.0

    for i, seq in enumerate(sequents, 1):
        raw   = seq['raw']
        gamma = seq['gamma']
        delta = seq['delta']

        result, elapsed, timed_out = prove_with_timeout(
            gamma, delta, max_depth, timeout_secs
        )
        total_time += elapsed

        if timed_out:
            status     = 'TIMEOUT'
            result_str = '?'
            n_timeout += 1
        else:
            status     = 'OK'
            result_str = 'VALID' if result else 'INVALID'
            if result: n_true  += 1
            else:      n_false += 1

        # Truncate long sequent text for display
        display = raw if len(raw) <= col_w else raw[:col_w-3] + '...'
        print(f"{i:>4}  {display:<{col_w}}  {result_str:<8}  {elapsed:>7.5f}s  {status}")

        rows.append({
            'line'   : seq['line'],
            'sequent': raw,
            'result' : result_str,
            'time_s' : f"{elapsed:.5f}",
            'status' : status,
        })

    # ── Summary ───────────────────────────────────────────────────────────────
    print('-' * len(header))
    print(f"\nSummary")
    print(f"  Total sequents : {len(sequents)}")
    print(f"  Valid          : {n_true}")
    print(f"  Invalid        : {n_false}")
    print(f"  Timed out      : {n_timeout}")
    print(f"  Total time     : {total_time:.5f}s")
    print(f"  Avg time/seq   : {total_time/len(sequents):.5f}s")

    # ── Optional CSV export ───────────────────────────────────────────────────
    if output_csv:
        with open(output_csv, 'w', newline='', encoding='utf-8') as f:
            writer = csv.DictWriter(f, fieldnames=['line','sequent','result','time_s','status'])
            writer.writeheader()
            writer.writerows(rows)
        print(f"\n  Results saved to: {output_csv}")

    print(f"{'='*65}\n")
    return rows


# ─────────────────────────────────────────────────────────────────────────────
# CLI entry point
# ─────────────────────────────────────────────────────────────────────────────

if __name__ == '__main__':
    ap = argparse.ArgumentParser(
        description='Batch prover — Algorithm 2 baseline',
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=__doc__
    )
    ap.add_argument('dataset',                   help='Path to dataset .txt file')
    ap.add_argument('--max-depth', type=int,  default=30,   metavar='N')
    ap.add_argument('--timeout',   type=int,  default=10,   metavar='N')
    ap.add_argument('--output',    type=str,  default=None, metavar='FILE',
                    help='Save results as CSV')
    ap.add_argument('--verbose',   action='store_true')
    args = ap.parse_args()

    run_batch(
        dataset_path  = args.dataset,
        max_depth     = args.max_depth,
        timeout_secs  = args.timeout,
        output_csv    = args.output,
        verbose       = args.verbose,
    )