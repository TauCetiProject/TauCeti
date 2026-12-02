/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Jacobian.Ultrametric
public import TauCeti.NumberTheory.LocalField.Haar.Module

/-!
# Analytic change of variables over a nonarchimedean local field

Let `K` be a nonarchimedean local field, normed compatibly with its topology, with normalized
absolute value `|·|_K` (`TauCeti.normalizedAbsoluteValue K`), and let `E` be a finite-dimensional
normed `K`-space whose norm is ultrametric, for instance `K ^ d` with the sup norm. Let `f` be
injective on a measurable set `s ⊆ E`, with an invertible strict derivative `f' x` at every
`x ∈ s`; a locally analytic isomorphism with locally analytic inverse is the main case. For every
additive Haar measure `μ` on `E`,

```text
∫ y in f '' s, g y ∂μ = ∫ x in s, |det f' x|_K • g (f x) ∂μ,
```

the nonarchimedean counterpart of Mathlib's
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`. The Jacobian is the normalized
absolute value of the determinant, and the formula holds in every characteristic. This file
specializes the change of variables over ultrametric spaces of
`TauCeti.MeasureTheory.Function.Jacobian.Ultrametric` to that Jacobian, through the linear scaling
law `MeasureTheory.Measure.addHaar_image_continuousLinearEquiv_of_isNonarchimedeanLocalField`.

These are the substitution formulas consumed by Haar measures attached to gauge forms on
`K`-analytic manifolds, whose chart measures are glued along analytic coordinate changes.

## Main results

* `MeasureTheory.lintegral_normalizedAbsoluteValue_det_eq_addHaar_image`: the Haar measure of the
  image `f '' s` is the integral of `|det f' x|_K` over `s`.
* `MeasureTheory.map_withDensity_normalizedAbsoluteValue_det_eq_addHaar`: the same as an equality
  of measures.
* `MeasureTheory.lintegral_image_eq_lintegral_normalizedAbsoluteValue_det_mul`,
  `MeasureTheory.integrableOn_image_iff_integrableOn_normalizedAbsoluteValue_det_smul`,
  `MeasureTheory.integral_image_eq_integral_normalizedAbsoluteValue_det_smul`: change of
  variables in lower Lebesgue and Bochner integrals.
* `MeasureTheory.integral_target_eq_integral_normalizedAbsoluteValue_det_smul`: the same for a
  partial homeomorphism between open sets.

## References

* P. Schneider, *p-Adic Lie Groups*, Springer, 2011, Proposition 6.4 and its proof.
* A. Weil, *Adeles and Algebraic Groups*, Birkhäuser, 1982, §2.2.
-/

public section

open Set ValuativeRel TauCeti

open scoped NNReal ENNReal

namespace MeasureTheory

/-- A finite-dimensional normed space over a nonarchimedean local field is proper. -/
private theorem properSpace_of_isNonarchimedeanLocalField (K : Type*) {E : Type*}
    [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] : ProperSpace E :=
  have : ProperSpace K := .of_locallyCompactSpace K
  FiniteDimensional.proper K E

/-- The real value of `|a|_K`, through `ℝ≥0` or directly. -/
private theorem coe_nnreal_normalizedAbsoluteValue {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (a : K) :
    ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ) = normalizedAbsoluteValue K a := by
  norm_cast

variable {K E : Type*} [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [IsUltrametricDist E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {f' : E → E ≃L[K] E} {s : Set E}

include μ in
/-- Each `f' x` multiplies `μ` by `|det f' x|_K`. -/
private theorem addHaar_image_eq_normalizedAbsoluteValue_det_mul (T : E ≃L[K] E) (t : Set E) :
    μ (T '' t) =
      ((normalizedAbsoluteValue K (LinearMap.det (T : E →ₗ[K] E)) : ℝ≥0) : ℝ≥0∞) * μ t :=
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := E)
  Measure.addHaar_image_continuousLinearEquiv_of_isNonarchimedeanLocalField μ T t

/-- **Haar measure of the image under a map with invertible strict derivatives.** If `f` is
injective on a measurable set `s`, with an invertible strict derivative `f' x` at every `x ∈ s`,
then `∫⁻ x in s, |det f' x|_K ∂μ = μ (f '' s)`. -/
theorem lintegral_normalizedAbsoluteValue_det_eq_addHaar_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x) (hinj : InjOn f s) :
    ∫⁻ x in s, ((normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ≥0) : ℝ≥0∞)
      ∂μ = μ (f '' s) :=
  have := properSpace_of_isNonarchimedeanLocalField K (E := E)
  lintegral_eq_addHaar_image_of_isUltrametricDist μ μ hs hf' hinj fun x _ ↦
    addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)

/-- **Change of variables over a local field, pushforward form.** If `f` is injective on a
measurable set `s`, with an invertible strict derivative `f' x` at every `x ∈ s`, then the
pushforward under `f` of the measure with density `|det f' x|_K` on `s` is `μ` on `f '' s`. -/
theorem map_withDensity_normalizedAbsoluteValue_det_eq_addHaar (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x) (hinj : InjOn f s) :
    ((μ.restrict s).withDensity fun x ↦
        ((normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ≥0) : ℝ≥0∞)).map f =
      μ.restrict (f '' s) :=
  have := properSpace_of_isNonarchimedeanLocalField K (E := E)
  map_withDensity_eq_addHaar_of_isUltrametricDist μ μ hs hf' hinj fun x _ ↦
    addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)

/-- **Change of variables in lower Lebesgue integrals over a local field.** If `f` is injective on
a measurable set `s`, with an invertible strict derivative `f' x` at every `x ∈ s`, then
`∫⁻ y in f '' s, g y ∂μ = ∫⁻ x in s, |det f' x|_K * g (f x) ∂μ` for every `g : E → ℝ≥0∞`. -/
theorem lintegral_image_eq_lintegral_normalizedAbsoluteValue_det_mul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x) (hinj : InjOn f s)
    (g : E → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μ = ∫⁻ x in s,
      ((normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ≥0) : ℝ≥0∞) * g (f x)
        ∂μ :=
  have := properSpace_of_isNonarchimedeanLocalField K (E := E)
  lintegral_image_eq_lintegral_mul_of_isUltrametricDist μ μ hs hf' hinj
    (fun x _ ↦ addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)) g

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Integrability in the change of variables over a local field.** If `f` is injective on a
measurable set `s`, with an invertible strict derivative `f' x` at every `x ∈ s`, then `g` is
integrable on `f '' s` if and only if `x ↦ |det f' x|_K • g (f x)` is integrable on `s`. -/
theorem integrableOn_image_iff_integrableOn_normalizedAbsoluteValue_det_smul
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x)
    (hinj : InjOn f s) (g : E → G) :
    IntegrableOn g (f '' s) μ ↔ IntegrableOn
      (fun x ↦ (normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ) • g (f x))
        s μ := by
  have := properSpace_of_isNonarchimedeanLocalField K (E := E)
  rw [integrableOn_image_iff_integrableOn_toReal_smul_of_isUltrametricDist μ μ hs hf' hinj
    (fun x _ ↦ addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)) g]
  simp [coe_nnreal_normalizedAbsoluteValue]

/-- **Change of variables in Bochner integrals over a local field.** If `f` is injective on a
measurable set `s`, with an invertible strict derivative `f' x` at every `x ∈ s`, then
`∫ y in f '' s, g y ∂μ = ∫ x in s, |det f' x|_K • g (f x) ∂μ` for every `g : E → G`. -/
theorem integral_image_eq_integral_normalizedAbsoluteValue_det_smul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x) (hinj : InjOn f s) (g : E → G) :
    ∫ y in f '' s, g y ∂μ = ∫ x in s,
      (normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ) • g (f x) ∂μ := by
  have := properSpace_of_isNonarchimedeanLocalField K (E := E)
  rw [integral_image_eq_integral_toReal_smul_of_isUltrametricDist μ μ hs hf' hinj
    (fun x _ ↦ addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)) g]
  simp [coe_nnreal_normalizedAbsoluteValue]

/-- **Change of variables between open sets over a local field.** For a partial homeomorphism
`e` of `E`, with an invertible strict derivative `f' x` at every point `x` of its (open) source,
`∫ y in e.target, g y ∂μ = ∫ x in e.source, |det f' x|_K • g (e x) ∂μ`. -/
theorem integral_target_eq_integral_normalizedAbsoluteValue_det_smul
    {e : OpenPartialHomeomorph E E}
    (hf' : ∀ x ∈ e.source, HasStrictFDerivAt e (f' x : E →L[K] E) x) (g : E → G) :
    ∫ y in e.target, g y ∂μ = ∫ x in e.source,
      (normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ) • g (e x) ∂μ := by
  rw [← e.image_source_eq_target]
  exact integral_image_eq_integral_normalizedAbsoluteValue_det_smul μ e.open_source.measurableSet
    hf' e.injOn g

end MeasureTheory
