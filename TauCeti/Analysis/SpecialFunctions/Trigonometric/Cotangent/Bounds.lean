/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Real cotangent bounds

The cotangent decreases strictly on `(0, π)`. Its symmetric absolute bound and its
comparison with the reciprocal give the constants in first-derivative estimates for
exponential sums. The total cotangent variation of a monotone or antitone sequence in
`(0, 1)` is bounded by twice a common bound on the absolute cotangents.
-/

public section

open Finset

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

/-- The cotangent variation of monotone phase differences in `(0, 1)` is at most twice
any common bound on their absolute cotangents. -/
theorem sum_range_abs_cot_pi_mul_sub_le {δ : ℕ → ℝ} {n : ℕ} {θ : ℝ}
    (hδ : ∀ i ≤ n, 0 < δ i ∧ δ i < 1)
    (hc : ∀ i ≤ n, |cot (π * δ i)| ≤ cot (π * θ))
    (hm : MonotoneOn δ (Set.Iic n) ∨ AntitoneOn δ (Set.Iic n)) :
    (∑ i ∈ range n, |cot (π * δ (i + 1)) - cot (π * δ i)|) ≤
      2 * cot (π * θ) := by
  have horder i (hi : i ≤ n) j (hj : j ≤ n) (hij : δ i ≤ δ j) :
      cot (π * δ j) ≤ cot (π * δ i) :=
    strictAntiOn_cot.antitoneOn
      ⟨mul_pos pi_pos (hδ i hi).1, mul_lt_of_lt_one_right pi_pos (hδ i hi).2⟩
      ⟨mul_pos pi_pos (hδ j hj).1, mul_lt_of_lt_one_right pi_pos (hδ j hj).2⟩
      (mul_le_mul_of_nonneg_left hij pi_pos.le)
  rcases hm with hm | hm
  · have hsum : (∑ i ∈ range n, |cot (π * δ (i + 1)) - cot (π * δ i)|) =
        cot (π * δ 0) - cot (π * δ n) := by
      rw [← sum_range_sub' (fun i ↦ cot (π * δ i)) n]
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      rw [abs_of_nonpos (sub_nonpos.mpr (horder i (by omega) (i + 1) (by omega)
        (hm hin.le
          (Nat.succ_le_of_lt hin) (by omega)))), neg_sub]
    rw [hsum]
    linarith [(abs_le.mp (hc 0 (by omega))).2, (abs_le.mp (hc n le_rfl)).1]
  · have hsum : (∑ i ∈ range n, |cot (π * δ (i + 1)) - cot (π * δ i)|) =
        cot (π * δ n) - cot (π * δ 0) := by
      rw [← sum_range_sub (fun i ↦ cot (π * δ i)) n]
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      exact abs_of_nonneg (sub_nonneg.mpr (horder (i + 1) (by omega) i (by omega)
        (hm hin.le
          (Nat.succ_le_of_lt hin) (by omega))))
    rw [hsum]
    linarith [(abs_le.mp (hc n le_rfl)).2, (abs_le.mp (hc 0 (by omega))).1]

end Real
