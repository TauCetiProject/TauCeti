/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Polar coordinates on `ℝ × ℝ`

Coordinate-region characterizations and half-angle integral reductions for Mathlib's `polarCoord`
chart on `ℝ × ℝ`.

## Main results

* `TauCeti.polarCoord_symm_mem_firstQuadrant_iff`: on the slit-plane target of `polarCoord`,
  `polarCoord.symm (r, ψ)` lies in the open first quadrant `(0, ∞) × (0, ∞)` exactly when
  `ψ ∈ (0, π / 2)`.
* `TauCeti.lintegral_Ioo_cos_mul_sin_comp_two_mul`: doubling the angle turns the polar-coordinate
  weight `cos ψ * sin ψ` on `(0, π / 2)` into `(1 / 4) * sin β` on `(0, π)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- On `polarCoord.target`, `polarCoord.symm (r, ψ)` lies in the open first quadrant
`(0, ∞) × (0, ∞)` if and only if `ψ ∈ (0, π / 2)`. -/
theorem polarCoord_symm_mem_firstQuadrant_iff {r ψ : ℝ} (hr : 0 < r)
    (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
    polarCoord.symm (r, ψ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔ ψ ∈ Ioo 0 (Real.pi / 2) := by
  simp only [polarCoord_symm_apply, mem_prod, mem_Ioi, mem_Ioo, mul_pos_iff_of_pos_left hr]
  constructor
  · rintro ⟨hcos, hsin⟩
    have hψ_pos : 0 < ψ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp at hsin
      · exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt hlt hψ.1) (not_lt.mpr hsin.le)
    refine ⟨hψ_pos, ?_⟩
    by_contra hge
    push Not at hge
    have hle0 : Real.cos ψ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos, hψ.2])
    exact absurd hcos (not_lt.mpr hle0)
  · rintro ⟨h1, h2⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h1], h2⟩,
      Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos, h2])⟩

/-- Doubling the angle turns the polar-coordinate half-angle weight `cos ψ * sin ψ` on
`(0, π / 2)` into `(1 / 4) * sin β` on `(0, π)`, with no measurability hypothesis on `g`. -/
theorem lintegral_Ioo_cos_mul_sin_comp_two_mul (g : ℝ → ℝ≥0∞) :
    ∫⁻ ψ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * g (2 * ψ) =
      (4 : ℝ≥0∞)⁻¹ * ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * g β := by
  have hpre : (fun ψ : ℝ ↦ 0 + (2 : ℝ) • ψ) ⁻¹' Ioo 0 Real.pi = Ioo 0 (Real.pi / 2) := by
    ext ψ
    simp only [mem_preimage, zero_add, smul_eq_mul, mem_Ioo]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  let F : ℝ → ℝ≥0∞ := fun β ↦ ENNReal.ofReal (Real.cos (β / 2) * Real.sin (β / 2)) * g β
  have hdil := Measure.setLIntegral_comp_add_smul (volume : Measure ℝ) F 0 two_ne_zero
    (Ioo 0 Real.pi)
  rw [hpre, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr zero_lt_two),
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat] at hdil
  have hLHS :
      (∫⁻ ψ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * g (2 * ψ)) =
        ∫⁻ ψ in Ioo 0 (Real.pi / 2), F (0 + (2 : ℝ) • ψ) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun ψ _ ↦ ?_
    simp [F, mul_div_cancel_left₀ ψ two_ne_zero]
  have hRHS (β : ℝ) : F β = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.sin β) * g β) := by
    have h : Real.cos (β / 2) * Real.sin (β / 2) = 2⁻¹ * Real.sin β := by
      linarith [two_mul_sin_half_mul_cos_half β]
    simp only [F, h, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, mul_assoc]
  rw [hLHS, hdil]
  simp_rw [hRHS]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero), ← mul_assoc,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

end TauCeti
