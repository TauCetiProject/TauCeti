/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# Substitution by the hyperbolic law of cosines

The triangle kernel converts an integral over the angle between two sides of a hyperbolic
triangle into an integral over the length of the opposite side.

Adapted from the proof of `boostMatrixElement_product_kernel` in B. Braams' `lean-SFVK`,
`SFVK/SU11/MatrixElements.lean` (Vilenkin–Klimyk, Vol. 1, §6.6.3).
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-- For positive side lengths `t₁, t₂`, the substitution
`cosh s = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ` takes `φ ∈ (0, π)` decreasingly onto
`s ∈ (|t₁ - t₂|, t₁ + t₂)`. The open intervals exclude the singular endpoints. -/
theorem integral_Ioo_comp_cosh_law (G : ℝ → ℂ) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    ∫ φ in Ioo 0 π, G (Real.cosh t₁ * Real.cosh t₂ + Real.sinh t₁ * Real.sinh t₂ * Real.cos φ) =
      ∫ s in Ioo |t₁ - t₂| (t₁ + t₂), G (Real.cosh s) *
        ((Real.sinh s / Real.sqrt ((Real.cosh (t₁ + t₂) - Real.cosh s) *
          (Real.cosh s - Real.cosh (t₁ - t₂))) : ℝ) : ℂ) := by
  set A := Real.cosh t₁ * Real.cosh t₂
  set B := Real.sinh t₁ * Real.sinh t₂
  set x : ℝ → ℝ := fun φ ↦ A + B * Real.cos φ
  set w : ℝ → ℝ := fun u ↦ (Real.sqrt ((A + B - u) * (u - (A - B))))⁻¹
  set H : ℝ → ℂ := fun u ↦ G u * (w u : ℂ)
  have hB : 0 < B := mul_pos (Real.sinh_pos_iff.mpr h₁) (Real.sinh_pos_iff.mpr h₂)
  have ha : Real.cosh |t₁ - t₂| = A - B := by rw [Real.cosh_abs, Real.cosh_sub]
  have hb : Real.cosh (t₁ + t₂) = A + B := Real.cosh_add t₁ t₂
  -- first substitution: `u = x φ` on `(0, π)`
  have hxa : StrictAntiOn x (Icc 0 π) := fun u hu v hv huv ↦
    add_lt_add_right (mul_lt_mul_of_pos_left (Real.strictAntiOn_cos hu hv huv) hB) A
  have hxends : x 0 = A + B ∧ x π = A - B := by simp [x, sub_eq_add_neg]
  have hdx (φ : ℝ) : HasDerivAt x (-(B * Real.sin φ)) φ := by
    simpa only [x, mul_neg] using ((Real.hasDerivAt_cos φ).const_mul B).const_add A
  have hφ : (∫ φ in Ioo (0 : ℝ) π, G (x φ)) = ∫ u in (A - B)..(A + B), H u := by
    rw [intervalIntegral.integral_eq_integral_Ioo_abs_deriv_smul_of_ne_zero
      (f := x) (f' := fun φ ↦ -(B * Real.sin φ)) Real.pi_pos.le (by fun_prop)
      (fun φ _ ↦ (hdx φ).hasDerivWithinAt)
      (fun φ h ↦ neg_ne_zero.mpr (mul_pos hB (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)).ne')
      (.inr hxends) (by rw [← hxends.1, ← hxends.2]; exact hxa.mapsTo_Ioo) H]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    have hpos := mul_pos hB (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
    have hwp : Real.sqrt ((A + B - x φ) * (x φ - (A - B))) = B * Real.sin φ := by
      rw [← Real.sqrt_sq hpos.le]
      congr 1
      linear_combination -(B ^ 2) * (Real.sin_sq_add_cos_sq φ)
    rw [abs_neg, abs_of_pos hpos, real_smul]
    simp only [H, w]
    rw [hwp, ofReal_inv]
    have hposC : ((B * Real.sin φ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    field_simp
  -- second substitution: `u = cosh s` on `(|t₁ - t₂|, t₁ + t₂)`
  have hab : |t₁ - t₂| ≤ t₁ + t₂ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsmono : StrictMonoOn Real.cosh (Icc |t₁ - t₂| (t₁ + t₂)) :=
    Real.cosh_strictMonoOn.mono fun s hs ↦ le_trans (abs_nonneg _) hs.1
  rw [hφ, intervalIntegral.integral_eq_integral_Ioo_abs_deriv_smul_of_ne_zero
    (f := Real.cosh) (f' := Real.sinh) hab Real.continuous_cosh.continuousOn
    (fun s _ ↦ (Real.hasDerivAt_cosh s).hasDerivWithinAt)
    (fun s h ↦ (Real.sinh_pos_iff.mpr ((abs_nonneg _).trans_lt h.1)).ne')
    (.inl ⟨ha, hb⟩) (by rw [← ha, ← hb]; exact hsmono.mapsTo_Ioo) H]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsinh : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr ((abs_nonneg _).trans hs.1.le)
  rw [abs_of_nonneg hsinh, real_smul]
  simp only [H, w]
  rw [← hb, ← ha, Real.cosh_abs, ofReal_inv, ofReal_div]
  ring

end TauCeti
