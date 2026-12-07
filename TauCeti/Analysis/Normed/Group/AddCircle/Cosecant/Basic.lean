/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Group.AddCircle.Cosecant.Weighted

/-!
# Cosecant row bound for well-spaced points on `UnitAddCircle`

This file recovers Bombieri's circular cosecant row bound for `δ`-separated finite families
from the weighted estimate with constant weights.

## References

* E. Bombieri, *A note on the large sieve*, Acta Arithmetica **18** (1971), 401–404, p. 404
  (the reciprocal-sine-squared row estimate).
-/

public section

open Real

namespace TauCeti

/-- Bombieri's cosecant row bound: for any `δ`-separated finite family in `UnitAddCircle` (`0 < δ`)
and any `i ∈ s`, `∑ j ∈ s.erase i, (sin (π * (x i - x j)) ^ 2)⁻¹ ≤ π ^ 2 / (12 * δ ^ 2)`. -/
theorem sum_erase_inv_sin_sq_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖)
    {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s.erase i, (sin (π * (x i - x j)) ^ 2)⁻¹ ≤ π ^ 2 / (12 * δ ^ 2) := by
  have hw := sum_spacing_div_sin_sq_le (δ := fun _ ↦ δ) hi hδ hsep
  have hsin (j : ι) : sin (π * (x j - x i)) ^ 2 = sin (π * (x i - x j)) ^ 2 := by
    rw [← neg_sub (x i) (x j)]
    simp only [mul_neg, sin_neg, neg_sq]
  simp only [hsin, div_eq_mul_inv δ, ← Finset.mul_sum] at hw
  have hπ : 48 ≤ π ^ 4 := calc
    48 ≤ (3 : ℝ) ^ 4 := by norm_num
    _ ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) pi_gt_three.le 4
  calc
    _ ≤ (4 / (π ^ 2 * δ)) / δ :=
      (le_div_iff₀ hδ).2 (by simpa only [mul_comm δ] using hw)
    _ ≤ _ := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hπ)]

end TauCeti
