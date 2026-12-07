/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power sums of bounded nonnegative values

For `1 ≤ q`, a finite family with `0 ≤ a j ≤ B` satisfies
`∑ j ∈ T, a j ^ q ≤ B ^ (q - 1) * ∑ j ∈ T, a j`. Taking `B` to be the arithmetic mean of
larger coordinates gives the power-sum estimate for tails after retaining the largest entries.
-/

public section

namespace Finset

/-- For `1 ≤ q`, the sum of `q`-th powers of nonnegative values bounded by `B` is at most
`B ^ (q - 1)` times their sum. -/
theorem sum_rpow_le_rpow_mul_sum {ι : Type*} (T : Finset ι) (a : ι → ℝ)
    {q B : ℝ} (hq : 1 ≤ q) (ha : ∀ j ∈ T, 0 ≤ a j ∧ a j ≤ B) :
    ∑ j ∈ T, a j ^ q ≤ B ^ (q - 1) * ∑ j ∈ T, a j := by
  calc ∑ j ∈ T, a j ^ q = ∑ j ∈ T, a j ^ (q - 1) * a j :=
        sum_congr rfl fun j hj ↦ by
          rw [← Real.rpow_add_one' (ha j hj).1 (by linarith), sub_add_cancel]
    _ ≤ ∑ j ∈ T, B ^ (q - 1) * a j :=
        sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (ha j hj).1 (ha j hj).2 (by linarith)) (ha j hj).1
    _ = _ := (mul_sum T _ _).symm

end Finset
