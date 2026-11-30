/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
import TauCeti.Geometry.Manifold.Polish
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Hausdorff measure of an injectively parametrized Riemannian patch

The Riemannian area formula with multiplicity identifies the normalized Hausdorff
measure on a patch with the pushforward of the Jacobian density on its parameter
domain. See Federer, *Geometric Measure Theory*, §3.2.
-/

public section

open Bundle Function Manifold MeasureTheory Set
open scoped Bundle ENNReal Manifold

namespace TauCeti

variable {E H M F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Fintype ι] [DecidableEq ι]

/-- On a measurable set where a locally Lipschitz parametrization is injective, the
Riemannian Jacobian integral equals the normalized Hausdorff measure of the image. -/
private theorem euclideanHausdorffMeasure_image_eq_lintegral_riemannianJacobian
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) (hs : MeasurableSet s)
    (hsO : s ⊆ O) (hi : InjOn f s) :
    μHE[Module.finrank ℝ F] (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) := by
  rw [b.lintegral_riemannianJacobian_eq_lintegral_encard (I := I) hO hf
    hs.nullMeasurableSet hsO]
  have h (y : M) : ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) =
      (f '' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    by_cases hy : y ∈ f '' s
    · obtain ⟨x, hx, rfl⟩ := hy
      have he : s ∩ f ⁻¹' {f x} = {x} := by
        ext z
        exact ⟨fun hz ↦ hi hz.1 hx hz.2, fun hz ↦ by simpa [mem_singleton_iff.mp hz] using hx⟩
      simp [he, mem_image_of_mem f hx]
    · have he : s ∩ f ⁻¹' {y} = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy ⟨x, hx.1, hx.2⟩
      simp [he, hy]
  simp_rw [h]
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  exact (lintegral_indicator_one (hs.image_of_continuousOn_injOn_chartedSpace F H
    (hf.continuousOn.mono hsO) hi)).symm

/-- The Riemannian Jacobian density on an injective parameter patch pushes forward to
normalized Hausdorff measure restricted to the image of the patch. -/
theorem _root_.OrthonormalBasis.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) (hs : MeasurableSet s)
    (hsO : s ⊆ O) (hi : InjOn f s) :
    Measure.map f ((volume.restrict s).withDensity
      (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x))) =
      μHE[Module.finrank ℝ F].restrict (f '' s) := by
  have hc := hf.continuousOn.mono hsO
  have hm := (hc.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous (volume.restrict s)
    (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)))
  ext A hA
  have hpre : MeasurableSet (f ⁻¹' A ∩ s) := hc.measurableSet_preimage_inter hs hA
  rw [Measure.map_apply_of_aemeasurable hm hA, withDensity_apply',
    Measure.restrict_restrict' hs, Measure.restrict_apply hA, ← image_preimage_inter]
  exact (euclideanHausdorffMeasure_image_eq_lintegral_riemannianJacobian (I := I) b hO hf
    hpre (inter_subset_right.trans hsO) (hi.mono inter_subset_right)).symm

/-- An integrand on an injectively parametrized patch can be integrated in
parameter coordinates by multiplying it by the Riemannian Jacobian. -/
theorem _root_.OrthonormalBasis.setIntegral_euclideanHausdorffMeasure_image_eq
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) (hs : MeasurableSet s)
    (hsO : s ⊆ O) (hi : InjOn f s) (g : M → G) :
    (∫ y in f '' s, g y ∂μHE[Module.finrank ℝ F]) =
      ∫ x in s, riemannianJacobian (I := I) b.toBasis f x • g (f x) := by
  let ρ : F → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)
  let μ := (volume.restrict s).withDensity ρ
  have hc := hf.continuousOn.mono hsO
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have he := hc.measurableEmbedding_chartedSpace F H hs hi
  have hm : AEMeasurable f μ :=
    (hc.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  have hμ : μ.restrict s = μ := by
    dsimp only [μ]
    rw [restrict_withDensity hs, Measure.restrict_restrict hs, inter_self]
  have hmap : Measure.map (s.domRestrict f)
      (μ.comap (Subtype.val : s → F)) = μHE[Module.finrank ℝ F].restrict (f '' s) := by
    rw [Set.domRestrict_eq, ← AEMeasurable.map_map_of_aemeasurable,
      map_comap_subtypeVal hs, hμ]
    · exact b.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure
        (I := I) hO hf hs hsO hi
    · rwa [map_comap_subtypeVal hs, hμ]
    · exact measurable_subtypeVal.aemeasurable
  have hρ : AEMeasurable ρ (volume.restrict s) :=
    (b.toBasis.aemeasurable_riemannianJacobian hs
      (fun x hx ↦ (hf.continuousOn x (hsO hx)).continuousAt (hO.mem_nhds (hsO hx)))).ennreal_ofReal
  rw [← hmap, he.integral_map]
  simp only [Set.domRestrict_apply]
  rw [integral_subtype_comap hs (fun x ↦ g (f x)), hμ]
  exact (integral_withDensity_eq_integral_toReal_smul₀ hρ
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ g (f x))).trans
    (by simp only [ρ, ENNReal.toReal_ofReal (riemannianJacobian_nonneg b.toBasis f _)])

end TauCeti
