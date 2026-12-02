/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Weighted area integration on injective regular parametrizations

For an injective map with injective derivative on a Borel set, pushing forward Lebesgue measure
weighted by the geometric Jacobian gives normalized Hausdorff measure on its image. This yields
weighted area integration and the corresponding Bochner integrability criterion in arbitrary
codimension. No global continuity or differentiability outside the parameter set is required.

The nonnegative formulas allow infinite integrals. The Bochner formula is accompanied by an
integrability equivalence, so finite surface integrals can be verified in parameter coordinates.
These results concern the regular injective case; singular derivatives and multiplicities are
not treated here.

The construction uses `MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`.
The measure transport adapts Mathlib's determinant change of variables in
`Mathlib.MeasureTheory.Function.Jacobian` to rectangular derivatives and `normDet`. The integral
formulas follow from it by `MeasureTheory.setLIntegral_image_eq_of_map_withDensity`,
`MeasureTheory.integrableOn_image_iff_of_map_withDensity` and
`MeasureTheory.setIntegral_image_eq_of_map_withDensity`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §3.3 (the area formula).
-/

public section

open MeasureTheory Measure Set Function Module
open scoped ENNReal

namespace TauCeti

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U}

/-- The restricted parametrization pushes forward the Jacobian-weighted parameter measure to
normalized Hausdorff measure on its image. The subtype formulation requires no measurable
extension of the parametrization outside its domain. -/
theorem restrict_map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hf : InjOn f s) :
    Measure.map (s.domRestrict f)
        (comap (↑) (volume.withDensity fun x ↦ ENNReal.ofReal (fderiv ℝ f x).normDet)) =
      (μHE[finrank ℝ U]).restrict (f '' s) := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have he := hcont.measurableEmbedding hs hf
  have hc := MeasurableEmbedding.subtypeVal hs
  apply Measure.ext
  intro t ht
  have hr : MeasurableSet (((↑) : s → U) '' (s.domRestrict f ⁻¹' t)) :=
    hc.measurableSet_image.2 (he.measurable ht)
  rw [Measure.map_apply he.measurable ht,
    comap_apply _ hc.injective (fun _ h ↦ hc.measurableSet_image.2 h) _ (he.measurable ht),
    withDensity_apply _ hr,
    MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hr
      (fun x hx ↦ hd x (Subtype.coe_image_subset s _ hx))
      (fun x hx ↦ hinj x (Subtype.coe_image_subset s _ hx))
      (hf.mono (Subtype.coe_image_subset s _)), Measure.restrict_apply ht]
  congr 1
  ext y
  simp only [mem_image, mem_preimage, domRestrict_apply, mem_inter_iff]
  aesop

/-- The pushforward identity of
`restrict_map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure`, written with the
parametrization itself in place of its subtype restriction. -/
private theorem map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hf : InjOn f s) :
    ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (fderiv ℝ f x).normDet).map f =
      (μHE[finrank ℝ U]).restrict (f '' s) := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have hF : AEMeasurable f ((volume.withDensity fun x ↦
      ENNReal.ofReal (fderiv ℝ f x).normDet).restrict s) := by
    rw [restrict_withDensity hs]
    exact (hcont.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← restrict_withDensity hs, ← Measure.map_domRestrict_comap_subtypeVal _ hs hF,
    restrict_map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure hs hd hinj hf]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Jacobian density `x ↦ ENNReal.ofReal (fderiv ℝ f x).normDet` is measurable. -/
private theorem aemeasurable_ofReal_normDet_fderiv (μ : Measure U) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (fderiv ℝ f x).normDet) μ :=
  (ENNReal.measurable_ofReal.comp
    (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ f))).aemeasurable

/-- Weighted area integration for an injective regular parametrization, with normalized
Hausdorff measure in the target. The weight need not be measurable. -/
theorem lintegral_image_eq_lintegral_normDet_fderiv_mul
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hf : InjOn f s) (g : V → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μHE[finrank ℝ U] =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet * g (f x) := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  exact setLIntegral_image_eq_of_map_withDensity hs (hcont.measurableEmbedding hs hf)
    (aemeasurable_ofReal_normDet_fderiv _) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    (map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure hs hd hinj hf) g

/-- The weighted injective area formula written with a weight on the parameter space.
The inverse on the image is unambiguous by injectivity on `s`. -/
theorem lintegral_normDet_fderiv_mul_eq_lintegral_invFunOn
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hf : InjOn f s) (g : U → ℝ≥0∞) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet * g x =
      ∫⁻ y in f '' s, g (invFunOn f s y) ∂μHE[finrank ℝ U] := by
  rw [lintegral_image_eq_lintegral_normDet_fderiv_mul hs hd hinj hf]
  exact setLIntegral_congr_fun hs fun x hx ↦ by rw [hf.leftInvOn_invFunOn hx]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Surface integrability is equivalent to integrability of the Jacobian-weighted pullback
under an injective regular parametrization. -/
theorem integrableOn_image_iff_integrableOn_normDet_fderiv_smul
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hf : InjOn f s) (g : V → F) :
    IntegrableOn g (f '' s) μHE[finrank ℝ U] ↔
      IntegrableOn (fun x ↦ (fderiv ℝ f x).normDet • g (f x)) s := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  simpa only [ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _)] using
    integrableOn_image_iff_of_map_withDensity hs (hcont.measurableEmbedding hs hf)
      (aemeasurable_ofReal_normDet_fderiv _) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
      (map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure hs hd hinj hf) g

/-- Bochner area integration for an injective regular parametrization. Integrability can be
checked by `integrableOn_image_iff_integrableOn_normDet_fderiv_smul`. -/
theorem integral_image_eq_integral_normDet_fderiv_smul
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hf : InjOn f s) (g : V → F) :
    ∫ y in f '' s, g y ∂μHE[finrank ℝ U] =
      ∫ x in s, (fderiv ℝ f x).normDet • g (f x) := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  simpa only [ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _)] using
    setIntegral_image_eq_of_map_withDensity hs (hcont.measurableEmbedding hs hf)
      (aemeasurable_ofReal_normDet_fderiv _) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
      (map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure hs hd hinj hf) g

end TauCeti
