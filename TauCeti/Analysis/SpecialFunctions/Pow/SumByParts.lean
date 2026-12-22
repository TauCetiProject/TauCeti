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
`x ↦ x ^ r` along `a` with the tangent line at the right endpoint of each step
(`ENNReal.rpow_le_rpow_add_ofReal_mul_rpow_sub_one_mul_tsub`), and then summing by parts with
truncated subtraction (`Monotone.sum_range_mul_tsub_eq`), bounds `a n ^ r` by `r` times the tails
`a n - a i`, weighted by the increments of the slopes `a i ^ (r - 1)`
(`ENNReal.rpow_le_ofReal_mul_add_sum_tsub_mul_tsub`). This is the pointwise inequality behind
Garsia's lemma for increasing predictable processes.

## References

* A. M. Garsia, *Martingale Inequalities: Seminar Notes on Recent Progress*, W. A. Benjamin, 1973.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- **Garsia's pointwise inequality.** Telescoping the power `x ↦ x ^ r` along an increasing
sequence `a` in `ℝ≥0∞` starting at `0` and summing by parts trades the increments of `a` for its
tails `a n - a i`, weighted by the increments of the slopes `a i ^ (r - 1)`. -/
theorem rpow_le_ofReal_mul_add_sum_tsub_mul_tsub (a : ℕ → ℝ≥0∞) (ha : Monotone a)
    (ha0 : a 0 = 0) {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    a n ^ r ≤ ENNReal.ofReal r * (a 0 ^ (r - 1) * (a n - a 0) +
      ∑ i ∈ Finset.range n, (a (i + 1) ^ (r - 1) - a i ^ (r - 1)) * (a n - a i)) := by
  -- Telescope the power along `a`, with the tangent line at the right endpoint of each step.
  have htel : a n ^ r ≤ a 0 ^ r +
      ENNReal.ofReal r * ∑ j ∈ Finset.range n, a (j + 1) ^ (r - 1) * (a (j + 1) - a j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc a (n + 1) ^ r
          ≤ a n ^ r + ENNReal.ofReal r * a (n + 1) ^ (r - 1) * (a (n + 1) - a n) :=
            rpow_le_rpow_add_ofReal_mul_rpow_sub_one_mul_tsub hr _ _
        _ ≤ _ := by
            rw [Finset.sum_range_succ, mul_add, ← add_assoc, mul_assoc]
            gcongr
  rw [ha0, zero_rpow_of_pos (by linarith), zero_add,
    Monotone.sum_range_mul_tsub_eq (v := fun j ↦ a j ^ (r - 1))
      (fun i j hij ↦ rpow_le_rpow (ha hij) (by linarith)) ha n] at htel
  exact htel

end ENNReal
