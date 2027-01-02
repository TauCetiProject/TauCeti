/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Associativity of the Stieltjes integral, and continuous linear maps

Let `f` be a function which, stopped at `t`, is right-continuous and of bounded variation, let `v`
be integrable against `df` up to `t`, and let `w` be integrable against the variation of `df`
weighted by `‖v‖`, up to `t`. The Stieltjes integral `g = ∫ B₂ (v, df)` is itself an integrator,
and integrating `w` against it is integrating against `df`:
`∫_{(⊥, t]} B₁ (w, dg) = ∫_{(⊥, t]} B₄ (B₃ (w, v), df)` when
`B₁ (x, B₂ (y, z)) = B₄ (B₃ (x, y), z)`.
For real functions and multiplication this reads `∫ w d(∫ v df) = ∫ w v df`.

A continuous linear map can also be moved between the integrand, the integrator and the bilinear
map which pairs them. This includes the case of integrators with values in a space of continuous
linear maps, such as a dual space, paired with the integrand by evaluation.

## Main results

* `BoundedVariationOn.stieltjesIntegral_assoc`: associativity of the Stieltjes integral.
* `BoundedVariationOn.integrable_stieltjesMeasureIic_stieltjesIntegral`: integrability against a
  Stieltjes integral.
* `ContinuousLinearMap.stieltjesIntegral_continuousLinearMap_comp` and
  `ContinuousLinearMap.stieltjesIntegral_continuousLinearMap_comp_right`: composing the integrand,
  respectively the integrator, with a continuous linear map.
* `ContinuousLinearMap.stieltjesIntegral_apply_comp_right` and
  `BoundedVariationOn.stieltjesIntegral_apply_smul_const`: the two corresponding identities for an
  integrator with values in a space of continuous linear maps.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §2 and §15.1.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/StieltjesIntegral.lean` by Rémy Degenne, declarations
`integrable_stieltjesMeasureIic_stieltjesIntegral`, `stieltjesIntegral_assoc`,
`stieltjesIntegral_continuousLinearMap_comp`, `stieltjesIntegral_continuousLinearMap_comp_right`,
`stieltjesIntegral_apply_comp_right` and `stieltjesIntegral_apply_smul_const`. Here the integrand
`v` only has to be integrable up to `t`, associativity only assumes that `f` stopped at `t` is
right-continuous and of bounded variation, and the identities which compose the integrator with a
continuous linear map do not assume right continuity.
-/

public section

open ContinuousLinearMap MeasureTheory MeasureTheory.VectorMeasure Set TauCeti
open scoped ENNReal

variable {ι E E' F F' G H J W : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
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

namespace ContinuousLinearMap

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace F'] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- A continuous linear map applied to the integrand can be moved into the bilinear map:
`∫ B (L ∘ v, df) = ∫ (B ∘ L) (v, df)`. -/
theorem stieltjesIntegral_continuousLinearMap_comp (B : E →L[ℝ] F →L[ℝ] G)
    (L : E' →L[ℝ] E) {v : ι → E'} (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B (fun s ↦ L (v s)) f t = stieltjesIntegral (B ∘L L) v f t := by
  rw [stieltjesIntegral_def, stieltjesIntegral_def]
  exact integral_continuousLinearMap_comp hv.restrict

/-- A continuous linear map applied to the integrator can be moved into the bilinear map:
`∫ B (v, d(M ∘ f)) = ∫ B' (v, df)`, where `B' x y = B x (M y)`. No right continuity is needed. -/
theorem stieltjesIntegral_continuousLinearMap_comp_right (B : E →L[ℝ] F' →L[ℝ] G)
    (M : F →L[ℝ] F') {v : ι → E} (hf : BoundedVariationOn (fun s ↦ f (min s t)) univ)
    (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B v (fun s ↦ M (f s)) t =
      stieltjesIntegral (M.precomp G ∘L B) v f t := by
  by_cases hG : CompleteSpace G
  swap
  · rw [stieltjesIntegral_def, stieltjesIntegral_def,
      VectorMeasure.integral_of_not_completeSpace hG,
      VectorMeasure.integral_of_not_completeSpace hG]
  have h : (mapRangeL M (stieltjesMeasureIic f t)).restrict (Ioc ⊥ t) =
      mapRangeL M ((stieltjesMeasureIic f t).restrict (Ioc ⊥ t)) :=
    restrict_mapRange _ M.toLinearMap.toAddMonoidHom M.continuous _
  rw [stieltjesIntegral_def, stieltjesIntegral_def,
    hf.stieltjesMeasureIic_continuousLinearMap_comp M, h]
  exact (map_integral_comp_eq_integral_mapRangeL _ hv.restrict (.id ℝ E) M (.id ℝ G)
    fun _ _ ↦ rfl).symm

/-- For an integrator `A` with values in a space of continuous linear maps, paired with the
integrand by evaluation, `∫ v d(A ∘ L) = ∫ (L ∘ v) dA`. -/
theorem stieltjesIntegral_apply_comp_right {A : ι → E →L[ℝ] W} (L : E' →L[ℝ] E) {v : ι → E'}
    (hA : BoundedVariationOn (fun s ↦ A (min s t)) univ)
    (hv : (stieltjesMeasureIic A t).Integrable v) :
    stieltjesIntegral (ContinuousLinearMap.apply ℝ W) v (fun s ↦ A s ∘L L) t =
      stieltjesIntegral (ContinuousLinearMap.apply ℝ W) (fun s ↦ L (v s)) A t := by
  have h : (L.precomp W).precomp W ∘L ContinuousLinearMap.apply ℝ W =
      ContinuousLinearMap.apply ℝ W ∘L L := by
    ext
    simp
  rw [stieltjesIntegral_continuousLinearMap_comp _ L hv, ← h]
  exact stieltjesIntegral_continuousLinearMap_comp_right (ContinuousLinearMap.apply ℝ W)
    (L.precomp W) hA hv

end ContinuousLinearMap

namespace BoundedVariationOn

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- For an integrator `A` with values in a space of continuous linear maps and a fixed vector `y`,
integrating `s ↦ φ s • y` against `dA` is integrating the real function `φ` against
`d(s ↦ A s y)`. -/
theorem stieltjesIntegral_apply_smul_const {A : ι → E →L[ℝ] W} {φ : ι → ℝ}
    (hA : BoundedVariationOn (fun s ↦ A (min s t)) univ)
    (hφ : (stieltjesMeasureIic A t).Integrable φ) (y : E) :
    stieltjesIntegral (ContinuousLinearMap.apply ℝ W) (fun s ↦ φ s • y) A t =
      stieltjesIntegral (lsmul ℝ ℝ) φ (fun s ↦ A s y) t := by
  have h : ContinuousLinearMap.apply ℝ W ∘L toSpanSingleton ℝ y =
      (ContinuousLinearMap.apply ℝ W y).precomp W ∘L lsmul ℝ ℝ := by
    ext
    simp
  refine (ContinuousLinearMap.stieltjesIntegral_continuousLinearMap_comp _
    (toSpanSingleton ℝ y) hφ).trans ?_
  rw [h]
  exact (ContinuousLinearMap.stieltjesIntegral_continuousLinearMap_comp_right _
    (ContinuousLinearMap.apply ℝ W y) hA hφ).symm

end BoundedVariationOn
