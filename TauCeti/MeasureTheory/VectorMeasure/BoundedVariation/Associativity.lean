/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Associativity of the Stieltjes integral

Let `f` be a function which, stopped at `t`, is right-continuous and of bounded variation, let `v`
be integrable against `df` up to `t`, and let `w` be integrable against the variation of `df`
weighted by `‖v‖`, up to `t`. The Stieltjes integral `g = ∫ B₂ (v, df)` is itself an integrator,
and integrating `w` against it is integrating against `df`:
`∫_{(⊥, t]} B₁ (w, dg) = ∫_{(⊥, t]} B₄ (B₃ (w, v), df)` when
`B₁ (x, B₂ (y, z)) = B₄ (B₃ (x, y), z)`.
For real functions and multiplication this reads `∫ w d(∫ v df) = ∫ w v df`.

## Main results

* `BoundedVariationOn.stieltjesIntegral_assoc`: associativity of the Stieltjes integral.
* `BoundedVariationOn.integrable_stieltjesMeasureIic_stieltjesIntegral`: integrability against a
  Stieltjes integral.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §2 and §15.1.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/StieltjesIntegral.lean` by Rémy Degenne, declarations
`integrable_stieltjesMeasureIic_stieltjesIntegral` and `stieltjesIntegral_assoc`. Here the integrand
`v` only has to be integrable up to `t`, and associativity only assumes that `f` stopped at `t` is
right-continuous and of bounded variation.
-/

public section

open MeasureTheory MeasureTheory.VectorMeasure Set TauCeti
open scoped ENNReal

variable {ι E E' F G H J : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
  [BorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : ι → F} {t : ι}

namespace BoundedVariationOn

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup J] [NormedSpace ℝ J] {v : ι → E'} {w : ι → E}

/-- `LocallyBoundedVariationOn.stieltjesMeasureIic_stieltjesIntegral`, with assumptions on `f`
stopped at `t` only. -/
private theorem stieltjesMeasureIic_stieltjesIntegral_of_comp_min {B : E' →L[ℝ] F →L[ℝ] H}
    (hf : BoundedVariationOn (fun s ↦ f (min s t)) univ)
    (hf_rc : IsRightContinuous fun s ↦ f (min s t))
    (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesMeasureIic (stieltjesIntegral B v f) t =
      (stieltjesMeasureIic f t).withDensity v B := by
  have h := hf.locallyBoundedVariationOn.stieltjesMeasureIic_stieltjesIntegral (B := B) (v := v)
    (t := t) hf_rc (by rwa [stieltjesMeasureIic_comp_min, min_self])
  rwa [funext (stieltjesIntegral_comp_min B v f t), stieltjesMeasureIic_comp_min,
    stieltjesMeasureIic_comp_min, min_self] at h

omit [NormedSpace ℝ E] in
/-- A function `w` which is integrable against the variation of `df` weighted by `‖v‖` is
integrable, up to `t`, against the Stieltjes integral `∫ B (v, df)`. -/
theorem integrable_stieltjesMeasureIic_stieltjesIntegral {B : E' →L[ℝ] F →L[ℝ] H}
    (hf : BoundedVariationOn (fun s ↦ f (min s t)) univ)
    (hf_rc : IsRightContinuous fun s ↦ f (min s t))
    (hv : (stieltjesMeasureIic f t).Integrable v)
    (hw : MeasureTheory.Integrable w
      ((stieltjesMeasureIic f t).variation.withDensity fun s ↦ ‖v s‖ₑ)) :
    (stieltjesMeasureIic (stieltjesIntegral B v f) t).Integrable w := by
  rw [hf.stieltjesMeasureIic_stieltjesIntegral_of_comp_min hf_rc hv]
  exact integrable_withDensity_of_integrable_withDensity_eNorm hw

/-- **Associativity of the Stieltjes integral**: if `B₁ x (B₂ y z) = B₄ (B₃ x y) z`, then
`∫ B₁ (w, d(∫ B₂ (v, df))) = ∫ B₄ (B₃ (w, v), df)` up to `t`, for `v` integrable against `df` and
`w` integrable against the variation of `df` weighted by `‖v‖`, both up to `t`. -/
theorem stieltjesIntegral_assoc {B₁ : E →L[ℝ] H →L[ℝ] G} {B₂ : E' →L[ℝ] F →L[ℝ] H}
    {B₃ : E →L[ℝ] E' →L[ℝ] J} {B₄ : J →L[ℝ] F →L[ℝ] G}
    (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z)
    (hf : BoundedVariationOn (fun s ↦ f (min s t)) univ)
    (hf_rc : IsRightContinuous fun s ↦ f (min s t))
    (hv : (stieltjesMeasureIic f t).Integrable v)
    (hw : MeasureTheory.Integrable w
      ((stieltjesMeasureIic f t).variation.withDensity fun s ↦ ‖v s‖ₑ)) :
    stieltjesIntegral B₁ w (stieltjesIntegral B₂ v f) t =
      stieltjesIntegral B₄ (fun s ↦ B₃ (w s) (v s)) f t := by
  have h : (stieltjesMeasureIic f t).restrict (Ioc ⊥ t) = stieltjesMeasureIic f t := by
    simpa only [stieltjesMeasureIic_comp_min, min_self] using
      hf.locallyBoundedVariationOn.restrict_Ioc_bot_stieltjesMeasureIic (t := t) hf_rc
  rw [stieltjesIntegral_def, stieltjesIntegral_def,
    hf.stieltjesMeasureIic_stieltjesIntegral_of_comp_min hf_rc hv, restrict_withDensity hv, h]
  exact integral_withDensity_eq_integral hB hv hw

end BoundedVariationOn
