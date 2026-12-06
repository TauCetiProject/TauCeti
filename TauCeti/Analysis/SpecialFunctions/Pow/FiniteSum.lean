/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power sums bounded by a dominating arithmetic mean

If every value on a nonempty finite set `S` dominates every nonnegative value on `T`,
then the sum of `q`-th powers on `T` is bounded by the `(q - 1)`-st power of the mean on `S`
times the sum on `T`, for `1 ≤ q`. This gives the power-sum estimate for tails after retaining
the largest coordinates.
-/

public section

namespace Finset

/-- If the values on a nonempty `S` dominate the nonnegative values on `T`, their mean bounds
those values and hence bounds the sum of `q`-th powers on `T`, for `1 ≤ q`. -/
theorem sum_rpow_le_rpow_mean_mul_sum {ι : Type*} (S T : Finset ι) (a : ι → ℝ)
    {q : ℝ} (hq : 1 ≤ q) (hS : S.Nonempty) (ha : ∀ j ∈ T, 0 ≤ a j)
    (hmax : ∀ i ∈ S, ∀ j ∈ T, a j ≤ a i) :
    ∑ j ∈ T, a j ^ q ≤ ((∑ i ∈ S, a i) / #S) ^ (q - 1) * ∑ j ∈ T, a j := by
  have hc (j : ι) (hj : j ∈ T) : a j ≤ (∑ i ∈ S, a i) / #S := by
    apply (le_div_iff₀' (Nat.cast_pos.mpr hS.card_pos)).mpr
    simpa only [nsmul_eq_mul] using S.card_nsmul_le_sum a (a j) (fun i hi ↦ hmax i hi j hj)
  calc ∑ j ∈ T, a j ^ q = ∑ j ∈ T, a j ^ (q - 1) * a j :=
        sum_congr rfl fun j hj ↦ by
          rw [← Real.rpow_add_one' (ha j hj) (by linarith), sub_add_cancel]
    _ ≤ ∑ j ∈ T, ((∑ i ∈ S, a i) / #S) ^ (q - 1) * a j :=
        sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (ha j hj) (hc j hj) (by linarith)) (ha j hj)
    _ = _ := (mul_sum T _ _).symm

end Finset
