/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real cotangent bounds

The cotangent decreases strictly between consecutive poles. On `(0, π)` its symmetric
absolute bound and its comparison with the reciprocal give the constants in first-derivative
estimates for exponential sums.
-/

public section

namespace Real

/-- Cotangent is strictly decreasing between `0` and `π`. -/
theorem strictAntiOn_cot : StrictAntiOn cot (Set.Ioo 0 π) := by
  intro x hx y hy hxy
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    div_lt_div_iff₀ (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) (by linarith [hx.1, hy.2] : y - x < π)
  rw [sin_sub] at h
  nlinarith

/-- Before the first positive pole, cotangent is at most the reciprocal. -/
theorem cot_le_inv {x : ℝ} (hx : 0 < x) (hπ : x < π) : cot x ≤ x⁻¹ := by
  by_cases hh : x < π / 2
  · have ht := le_tan hx.le hh
    have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh⟩
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    rw [cot_eq_cos_div_sin, inv_eq_one_div, div_le_div_iff₀
      (sin_pos_of_pos_of_lt_pi hx hπ) hx]
    nlinarith
  · rw [cot_eq_cos_div_sin]
    have hc := cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hh) (by linarith : x ≤ π + π / 2)
    exact (div_nonpos_of_nonpos_of_nonneg hc
      (sin_pos_of_pos_of_lt_pi hx hπ).le).trans (inv_nonneg.mpr hx.le)

/-- On the symmetric interval `[x, π - x]`, the absolute cotangent is at most `cot x`. -/
theorem abs_cot_le_cot {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π - x) :
    |cot y| ≤ cot x := by
  have hxπ : x < π := by linarith
  have hymem : y ∈ Set.Ioo 0 π := ⟨by linarith, by linarith⟩
  rw [abs_le]
  constructor
  · have h := strictAntiOn_cot.antitoneOn hymem
      (by constructor <;> linarith : π - x ∈ Set.Ioo 0 π) hy
    simpa [cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div] using h
  · exact strictAntiOn_cot.antitoneOn ⟨hx, hxπ⟩ hymem hxy

end Real
