/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.LaplaceTransform.Basic

/-!
# Laplace transforms on vertical lines as Fourier integrals

On the vertical line through `s`, the one-sided Laplace transform is a Fourier integral: the value
at `s + i y` is the angular-frequency Fourier integral at `y` of the damped function
`t ↦ exp (-s t) • f t`,

`∫ t, exp (-(s + i y) t) • f t ∂μ = ∫ t, exp (-i y t) • (exp (-s t) • f t) ∂μ`.

In Mathlib's vector Fourier integral this is the character `Real.probChar`, `x ↦ exp (i x)`, paired
by multiplication `LinearMap.mul ℝ ℝ`. This identification lets Laplace transforms be handled with
Mathlib's Fourier API, for instance its Fubini identity
`VectorFourier.integral_fourierIntegral_smul_eq_flip` and its continuity theorem
`VectorFourier.fourierIntegral_continuous`.

## Main results

* `TauCeti.HasLaplace.fourierIntegral_probChar_eq`: if `f` has Laplace transform `z` at `s + i y`,
  then the Fourier integral of `t ↦ exp (-s t) • f t` at `y` is `z`.
-/

public section

open Complex MeasureTheory

namespace TauCeti

/-- **A Laplace transform on a vertical line is a Fourier integral.** If `f` has Laplace transform
`z` at `s + i y` with respect to `μ`, then the Fourier integral of the damped function
`t ↦ exp (-s t) • f t` at frequency `y`, for the character `Real.probChar` and the pairing
`LinearMap.mul ℝ ℝ`, that is `∫ t, exp (-i y t) • (exp (-s t) • f t) ∂μ`, is `z`. -/
theorem HasLaplace.fourierIntegral_probChar_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {s : ℂ} {z : E} {y : ℝ} {μ : Measure ℝ}
    (hf : HasLaplace f (s + y * I) z μ) :
    VectorFourier.fourierIntegral Real.probChar μ (LinearMap.mul ℝ ℝ)
      (fun t ↦ cexp (-s * t) • f t) y = z := by
  have h : HasLaplace (fun t : ℝ ↦ cexp (-(y * I) * t) • f t) s z μ :=
    HasLaplace.cexp_mul_smul (by rwa [sub_neg_eq_add])
  rw [VectorFourier.fourierIntegral_probChar, ← h.integral_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [LinearMap.mul_apply', smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end TauCeti
