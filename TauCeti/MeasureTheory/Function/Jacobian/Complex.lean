/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Change of variables on complex vector spaces

Let `E` be a finite-dimensional complex normed space with an additive Haar measure `μ`, and let `f`
be injective on a measurable set `s`, with a complex-linear derivative `f' x` at every `x ∈ s`. Then

```text
∫ y in f '' s, g y ∂μ = ∫ x in s, |det f' x|² • g (f x) ∂μ,
```

where `det f' x` is the complex determinant. This is Mathlib's real change of variables
(`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`), because the real determinant of a
complex-linear map is the squared modulus of its complex determinant. The factor `|z|² = z * conj z`
is the normalized absolute value of the local field `ℂ`, so the formula has the same shape as over
`ℝ` and over a nonarchimedean local field
(`MeasureTheory.integral_image_eq_integral_normalizedAbsoluteValue_det_smul`). It does not depend
on the normalization of `μ`. The linear case, where `f` is a complex-linear map, is
`MeasureTheory.Measure.addHaar_image_complexLinearMap` in
`TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar`.

## Main results

* `MeasureTheory.lintegral_normSq_det_fderiv_eq_addHaar_image`: the measure of `f '' s` is the
  integral of `|det f' x|²` over `s`. Here `s` need only be null measurable.
* `MeasureTheory.addHaar_image_le_lintegral_normSq_det_fderiv`: without injectivity, the measure of
  `f '' s` is at most that integral.
* `MeasureTheory.lintegral_image_eq_lintegral_normSq_det_fderiv_mul`,
  `MeasureTheory.integrableOn_image_iff_integrableOn_normSq_det_fderiv_smul`,
  `MeasureTheory.integral_image_eq_integral_normSq_det_fderiv_smul`: change of variables in lower
  Lebesgue and Bochner integrals.
-/

public section

open Set

open scoped ENNReal

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {f' : E → E →L[ℂ] E} {s : Set E}

/-- **Haar measure of the image under a complex differentiable map.** If `f` is injective on a
null measurable set `s`, with complex derivative `f' x` at every `x ∈ s`, then the measure of
`f '' s` is the integral of `|det f' x|²` over `s`. -/
theorem lintegral_normSq_det_fderiv_eq_addHaar_image (hs : NullMeasurableSet s μ)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    ∫⁻ x in s, ENNReal.ofReal (Complex.normSq (f' x).det) ∂μ = μ (f '' s) := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.abs_det_restrictScalars_eq_normSq] using
    lintegral_abs_det_fderiv_eq_addHaar_image₀ μ hs (fun x hx ↦ (hf' x hx).restrictScalars ℝ) hf

/-- **Haar measure of the image under a complex differentiable map, without injectivity.** If `f`
has complex derivative `f' x` at every point `x` of a measurable set `s`, then the measure of
`f '' s` is at most the integral of `|det f' x|²` over `s`. -/
theorem addHaar_image_le_lintegral_normSq_det_fderiv (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    μ (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal (Complex.normSq (f' x).det) ∂μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.abs_det_restrictScalars_eq_normSq] using
    addHaar_image_le_lintegral_abs_det_fderiv μ hs fun x hx ↦ (hf' x hx).restrictScalars ℝ

/-- **Complex change of variables in lower Lebesgue integrals.** -/
theorem lintegral_image_eq_lintegral_normSq_det_fderiv_mul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) (g : E → ℝ≥0∞) :
    ∫⁻ x in f '' s, g x ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (Complex.normSq (f' x).det) * g (f x) ∂μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.abs_det_restrictScalars_eq_normSq] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs
      (fun x hx ↦ (hf' x hx).restrictScalars ℝ) hf g

/-- **Integrability in the complex change of variables.** -/
theorem integrableOn_image_iff_integrableOn_normSq_det_fderiv_smul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) (g : E → F) :
    IntegrableOn g (f '' s) μ ↔
      IntegrableOn (fun x ↦ Complex.normSq (f' x).det • g (f x)) s μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.abs_det_restrictScalars_eq_normSq] using
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs
      (fun x hx ↦ (hf' x hx).restrictScalars ℝ) hf g

/-- **Complex change of variables in Bochner integrals.** -/
theorem integral_image_eq_integral_normSq_det_fderiv_smul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) (g : E → F) :
    ∫ x in f '' s, g x ∂μ = ∫ x in s, Complex.normSq (f' x).det • g (f x) ∂μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.abs_det_restrictScalars_eq_normSq] using
    integral_image_eq_integral_abs_det_fderiv_smul μ hs
      (fun x hx ↦ (hf' x hx).restrictScalars ℝ) hf g

end MeasureTheory
