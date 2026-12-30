/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Inversion

/-!
# Fourier inversion in angular frequency

Mathlib's Fourier transform `𝓕 f ξ = ∫ v, exp (-2πi ⟪v, ξ⟫) • f v` uses ordinary frequencies. With
the kernel `exp (-i ⟪v, w⟫)`, that is, with the angular frequency `w = 2πξ`, the inversion formula
on a real inner product space of dimension `n` has the constant `(2π)⁻ⁿ`.

## Main results

* `Real.fourier_eq_integral_cexp_neg_inner_two_pi_smul`: the Fourier transform at `ξ` is the
  integral with the angular kernel at `2πξ`.
* `MeasureTheory.Integrable.integral_cexp_inner_smul_integral_cexp_neg_inner`: Fourier inversion
  in angular frequency at a point of continuity.

The statement follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/Analysis/Fourier/RadianInversion.lean`, `Real.radianFourierIntegral_inversion`.
-/

public section

open MeasureTheory Module Real
open scoped FourierTransform RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier transform at the frequency `ξ` is the integral with the kernel `exp (-i ⟪v, w⟫)`
at the angular frequency `w = 2πξ`. -/
theorem Real.fourier_eq_integral_cexp_neg_inner_two_pi_smul (f : V → E) (ξ : V) :
    𝓕 f ξ = ∫ v, Complex.exp (-(⟪v, (2 * π) • ξ⟫ * Complex.I)) • f v := by
  rw [Real.fourier_eq']
  congr 1 with v
  rw [inner_smul_right]
  push_cast
  ring_nf

/-- **Fourier inversion in angular frequency**: if `f` and `w ↦ ∫ v, exp (-i ⟪v, w⟫) • f v` are
integrable on a real inner product space of dimension `n` and `f` is continuous at `x`, then
`(2π)⁻ⁿ ∫ w, exp (i ⟪x, w⟫) • ∫ v, exp (-i ⟪v, w⟫) • f v = f x`. -/
theorem MeasureTheory.Integrable.integral_cexp_inner_smul_integral_cexp_neg_inner
    [CompleteSpace E] {f : V → E} {x : V} (hf : Integrable f)
    (hF : Integrable fun w : V ↦ ∫ v, Complex.exp (-(⟪v, w⟫ * Complex.I)) • f v)
    (hx : ContinuousAt f x) :
    ((2 * π) ^ finrank ℝ V)⁻¹ • ∫ w, Complex.exp (⟪x, w⟫ * Complex.I) •
      ∫ v, Complex.exp (-(⟪v, w⟫ * Complex.I)) • f v = f x := by
  have hF' : Integrable (𝓕 f) := by
    simpa only [← Real.fourier_eq_integral_cexp_neg_inner_two_pi_smul] using
      hF.comp_smul two_pi_pos.ne'
  rw [← hf.fourierInv_fourier_eq hF' hx, Real.fourierInv_eq',
    ← Measure.integral_comp_smul_of_nonneg volume _ (2 * π) (hR := two_pi_pos.le)]
  simp only [Real.fourier_eq_integral_cexp_neg_inner_two_pi_smul, inner_smul_right,
    real_inner_comm x, mul_assoc]
