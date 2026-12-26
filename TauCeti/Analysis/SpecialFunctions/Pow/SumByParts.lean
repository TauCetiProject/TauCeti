/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Algebra.Order.BigOperators.Sum.TsubByParts
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Powers of increasing sequences, summed by parts

For an increasing sequence `a` in `ℝ≥0∞` starting at `0` and `1 ≤ r`, telescoping the power
`x ↦ x ^ r` along `a`, the partial sums of its increments, with the tangent line at the right
endpoint of each step (`ENNReal.min_sum_rpow_le`), and then summing by parts with
truncated subtraction (`Monotone.sum_range_mul_tsub_eq`), bounds `a n ^ r` by `r` times the sum of
the initial term `a 0 ^ (r - 1) * (a n - a 0)` and the tails `a n - a i`, weighted by the
increments of the slopes `a i ^ (r - 1)` (`ENNReal.rpow_le_ofReal_mul_add_sum_tsub_mul_tsub`).
The initial term vanishes for `r > 1`; at `r = 1`, where `0 ^ 0 = 1`, it is `a n`. This is the
pointwise inequality behind Garsia's lemma for increasing predictable processes.

## References

* A. M. Garsia, *Martingale Inequalities: Seminar Notes on Recent Progress*, W. A. Benjamin, 1973.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- **Garsia's pointwise inequality.** For an increasing sequence `a` in `ℝ≥0∞` with `a 0 = 0`
and `1 ≤ r`, `a n ^ r` is at most `r` times
`a 0 ^ (r - 1) (a n - a 0) + ∑_{i < n} (a (i + 1) ^ (r - 1) - a i ^ (r - 1)) (a n - a i)`.
The first term matters only at `r = 1`, where `0 ^ 0 = 1`. -/
theorem rpow_le_ofReal_mul_add_sum_tsub_mul_tsub (a : ℕ → ℝ≥0∞) (ha : Monotone a)
    (ha0 : a 0 = 0) {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    a n ^ r ≤ ENNReal.ofReal r * (a 0 ^ (r - 1) * (a n - a 0) +
      ∑ i ∈ Finset.range n, (a (i + 1) ^ (r - 1) - a i ^ (r - 1)) * (a n - a i)) := by
  -- Telescope the power along the partial sums of the increments of `a`, which are the values
  -- of `a`, with the tangent line at the right endpoint of each step.
  have hsum (j : ℕ) : ∑ i ∈ Finset.range j, (a (i + 1) - a i) = a j := by
    simpa [ha0] using ha.add_sum_range_tsub j
  have htel := min_sum_rpow_le (Finset.range n) (fun i ↦ a (i + 1) - a i) ∞ hr
  rw [min_top_right, hsum, Finset.sum_congr rfl fun j hj ↦ by
    rw [show {i ∈ Finset.range n | i ≤ j} = Finset.range (j + 1) by
      ext i; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega,
      hsum, min_top_right]] at htel
  rwa [Monotone.sum_range_mul_tsub_eq (v := fun j ↦ a j ^ (r - 1))
    (fun i j hij ↦ rpow_le_rpow (ha hij) (by linarith)) ha n] at htel

end ENNReal
