/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Fourier transforms of zero-extended half-line functions

The half-line integral of `f s * exp (2 i s x)` is Mathlib's real Fourier transform of the zero
extension of `f` from `[0, ∞)` to `ℝ`, evaluated at frequency `-x / π`. Conversely, the Fourier
transform of an integrable function on `ℝ` folds onto `(0, ∞)`
(`MeasureTheory.Integrable.fourier_eq_setIntegral_Ioi`).
-/

public section

open Complex MeasureTheory Set
open scoped FourierTransform

namespace TauCeti

/-- The half-line integral of `f s * exp (2 i s x)` is the Fourier transform of the zero
extension of `f` at frequency `-x / π`. -/
theorem integral_Ioi_mul_exp_eq_fourier_indicator (f : ℝ → ℂ) (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), f s * exp (2 * I * (s * x))) = 𝓕 ((Ici 0).indicator f) (-x / Real.pi) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← indicator_smul,
    integral_indicator measurableSet_Ici, ← integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  have hphase : ((-2 * Real.pi * s * (-x / Real.pi) : ℝ) : ℂ) * I = 2 * I * (s * x) := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hphase, smul_eq_mul, mul_comm]

end TauCeti

/-- The Fourier transform of an integrable function on `ℝ`, folded onto `(0, ∞)`:
`𝓕 F ξ = ∫₀^∞ (e^{-2πixξ} F x + e^{2πixξ} F (-x)) dx`. -/
theorem MeasureTheory.Integrable.fourier_eq_setIntegral_Ioi {F : ℝ → ℂ} (hF : Integrable F)
    (ξ : ℝ) :
    𝓕 F ξ = ∫ x in Ioi (0 : ℝ), (exp (-(2 * Real.pi * x * ξ : ℝ) * I) * F x +
      exp ((2 * Real.pi * x * ξ : ℝ) * I) * F (-x)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, integral_eq_setIntegral_Ioi_add_comp_neg]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul]
    congr 3 <;> push_cast <;> ring
  · simpa only [Real.fourierChar_apply, Circle.smul_def, Real.inner_apply, mul_neg,
      neg_mul, mul_assoc, mul_comm ξ] using (Real.fourierIntegral_convergent_iff ξ).2 hF
