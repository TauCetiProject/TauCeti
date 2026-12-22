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
on the normalization of `μ`.

## Main results

* `MeasureTheory.Measure.addHaar_image_complexLinearMap`: a complex-linear map `L` multiplies `μ` by
  `|det L|²`, and `MeasureTheory.Measure.map_complexLinearMap_addHaar_eq_smul_addHaar`: if
  `det L ≠ 0`, the pushforward of `μ` under `L` is `|det L|⁻² • μ`.
* `MeasureTheory.lintegral_normSq_det_fderiv_eq_addHaar_image`: the measure of `f '' s` is the
  integral of `|det f' x|²` over `s`.
* `MeasureTheory.lintegral_image_eq_lintegral_normSq_det_fderiv_mul`,
  `MeasureTheory.integrableOn_image_iff_integrableOn_normSq_det_fderiv_smul`,
  `MeasureTheory.integral_image_eq_integral_normSq_det_fderiv_smul`: change of variables in lower
  Lebesgue and Bochner integrals.
-/

public section

open Set

open scoped ENNReal

namespace MeasureTheory

/-- The real Jacobian factor of a complex-linear map is the squared modulus of its complex
determinant. -/
private theorem abs_det_restrictScalars {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) : |(L.restrictScalars ℝ).det| = Complex.normSq L.det :=
  (congrArg abs (LinearMap.det_restrictScalars_eq_normSq (L : E →ₗ[ℂ] E))).trans
    (abs_of_nonneg (Complex.normSq_nonneg _))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {f' : E → E →L[ℂ] E} {s : Set E}

/-- A complex-linear map `L` multiplies additive Haar measure by `|det L|²`. -/
theorem Measure.addHaar_image_complexLinearMap (L : E →ₗ[ℂ] E) (s : Set E) :
    μ (L '' s) = ENNReal.ofReal (Complex.normSq L.det) * μ s := by
  have : FiniteDimensional ℝ E := .complexToReal E
  have h := Measure.addHaar_image_linearMap μ (L.restrictScalars ℝ) s
  rwa [LinearMap.det_restrictScalars_eq_normSq, abs_of_nonneg (Complex.normSq_nonneg _)] at h

/-- The pushforward of additive Haar measure under a complex-linear map `L` with nonzero determinant
is `|det L|⁻² • μ`. -/
theorem Measure.map_complexLinearMap_addHaar_eq_smul_addHaar {L : E →ₗ[ℂ] E} (hL : L.det ≠ 0) :
    μ.map L = ENNReal.ofReal (Complex.normSq L.det)⁻¹ • μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ (f := L.restrictScalars ℝ)
    (LinearMap.det_restrictScalars_pos hL).ne'
  rwa [LinearMap.det_restrictScalars_eq_normSq,
    abs_of_nonneg (inv_nonneg.2 (Complex.normSq_nonneg _))] at h

/-- **Haar measure of the image under a complex differentiable map.** If `f` is injective on a
measurable set `s`, with complex derivative `f' x` at every `x ∈ s`, then the measure of `f '' s` is
the integral of `|det f' x|²` over `s`. -/
theorem lintegral_normSq_det_fderiv_eq_addHaar_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    ∫⁻ x in s, ENNReal.ofReal (Complex.normSq (f' x).det) ∂μ = μ (f '' s) := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [abs_det_restrictScalars] using
    lintegral_abs_det_fderiv_eq_addHaar_image μ hs (fun x hx ↦ (hf' x hx).restrictScalars ℝ) hf

/-- **Complex change of variables in lower Lebesgue integrals.** -/
theorem lintegral_image_eq_lintegral_normSq_det_fderiv_mul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) (g : E → ℝ≥0∞) :
    ∫⁻ x in f '' s, g x ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (Complex.normSq (f' x).det) * g (f x) ∂μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [abs_det_restrictScalars] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs
      (fun x hx ↦ (hf' x hx).restrictScalars ℝ) hf g

/-- **Integrability in the complex change of variables.** -/
theorem integrableOn_image_iff_integrableOn_normSq_det_fderiv_smul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) (g : E → F) :
    IntegrableOn g (f '' s) μ ↔
      IntegrableOn (fun x ↦ Complex.normSq (f' x).det • g (f x)) s μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [abs_det_restrictScalars] using
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs
      (fun x hx ↦ (hf' x hx).restrictScalars ℝ) hf g

/-- **Complex change of variables in Bochner integrals.** -/
theorem integral_image_eq_integral_normSq_det_fderiv_smul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) (g : E → F) :
    ∫ x in f '' s, g x ∂μ = ∫ x in s, Complex.normSq (f' x).det • g (f x) ∂μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [abs_det_restrictScalars] using
    integral_image_eq_integral_abs_det_fderiv_smul μ hs
      (fun x hx ↦ (hf' x hx).restrictScalars ℝ) hf g

end MeasureTheory
