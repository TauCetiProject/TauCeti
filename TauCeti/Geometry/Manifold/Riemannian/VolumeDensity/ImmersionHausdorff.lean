/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Covering.DisjointCover
import TauCeti.MeasureTheory.Integral.FiberCardinality

/-!
# Riemannian volume and Hausdorff measure of an immersed manifold

Let `f : M → N` be a `C¹` map between Riemannian manifolds whose tangent maps preserve the inner
products: an isometric immersion. Let `M` be Lindelöf (equivalently, second countable) and without
boundary. If `M` has dimension `k`, then `f` carries the Riemannian volume of `M` to the normalized
`k`-dimensional Hausdorff measure of `N`, for the Riemannian distance of `N`, weighted by the number
of points of the fibres of `f`
(`TauCeti.map_riemannianVolume_eq_withDensity_encard_of_inner_mfderiv`). On a measurable subset of
`M` this is the area formula `TauCeti.riemannianVolume_eq_lintegral_encard_of_inner_mfderiv`, where
the number of points is almost everywhere measurable by
`TauCeti.aemeasurable_encard_inter_fiber_of_inner_mfderiv`. For an injective `f` the image measure
is the Hausdorff measure on the range of `f`, by
`TauCeti.map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_contMDiff_of_inner_mfderiv`.

For an injective map to an inner product space that is only differentiable, see
`TauCeti.map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_inner_mfderiv`.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, §3.2 (the area formula, including maps
  into Riemannian manifolds).
-/

public section

open Bundle Filter Function MeasureTheory Measure Module Set
open scoped ENNReal InnerProductSpace Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [EMetricSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [MeasurableSpace N] [BorelSpace N] {f : M → N}

/-- The area formula for a `C¹` map that is isometric on the tangent spaces at the points of a
measurable subset `u` of a chart source. -/
private theorem aemeasurable_encard_and_riemannianVolume_eq_lintegral_encard_of_subset_chart
    (hf : ContMDiff I J 1 f) {α : M} {u : Set M} (hu : MeasurableSet u)
    (huα : u ⊆ (chartAt H α).source)
    (hinner : ∀ x ∈ u, ∀ v w : TangentSpace I x,
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    AEMeasurable (fun y ↦ ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] ∧
      riemannianVolume I M u = ∫⁻ y, ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] := by
  -- Parametrize `u` by the inverse chart `g` on a subset `s` of a Euclidean space.
  have hP : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) = finrank ℝ E :=
    finrank_euclideanSpace_fin
  obtain ⟨O, s, hO, hs, hsO, hg, hgD, hginj, hgs, hvol⟩ :=
    exists_euclidean_parametrization_of_subset_chart (I := I) hu huα
  set g := Manifold.chartInvMap (I := I) α
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (finrank ℝ E)))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) :
        EuclideanSpace ℝ (Fin (finrank ℝ E)) → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E)))) (n := 1)
  have hfg : LocallyLipschitzOn O (f ∘ g) := fun y hy ↦ by
    obtain ⟨K, t, ht, hK⟩ :=
      ((hf.comp_contMDiffOn hg).contMDiffAt (hO.mem_nhds hy)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  -- The fibres of `f` in `u` are those of `f ∘ g` in `s`.
  have hfib (y : N) : (s ∩ (f ∘ g) ⁻¹' {y}).encard = (u ∩ f ⁻¹' {y}).encard := by
    rw [← (hginj.mono inter_subset_left).encard_image, preimage_comp,
      image_inter_preimage, hgs]
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  constructor
  · have h := hfg.aemeasurable_tsum_fiber_of_isOpen (I := J) hO hs.nullMeasurableSet hsO
      (w := fun _ ↦ 1) aemeasurable_const
    simpa only [ENNReal.tsum_set_one, hfib, hP] using h
  have harea := b.lintegral_riemannianJacobian_eq_lintegral_encard (I := J) hO hfg
    hs.nullMeasurableSet hsO
  simp only [hfib, finrank_euclideanSpace_fin] at harea
  rw [hvol, ← harea]
  exact setLIntegral_congr_fun hs fun y hy ↦ congrArg ENNReal.ofReal
    (b.toBasis.riemannianJacobian_postcomp_of_inner_mfderiv
      (mdifferentiableAt_of_isInvertible_mfderiv (hgD y (hsO hy)))
      (hinner (g y) (hgs ▸ mem_image_of_mem g hy))).symm

/-- The area formula for a `C¹` map that is isometric on the tangent spaces at the points of a
measurable set `u`, together with the measurability of the integrand. -/
private theorem aemeasurable_encard_and_riemannianVolume_eq_lintegral_encard_of_inner_mfderiv
    (hf : ContMDiff I J 1 f) {u : Set M} (hu : MeasurableSet u)
    (hinner : ∀ x ∈ u, ∀ v w : TangentSpace I x,
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    AEMeasurable (fun y ↦ ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] ∧
      riemannianVolume I M u = ∫⁻ y, ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] := by
  rcases isEmpty_or_nonempty M with hM | hM
  · simp [Set.eq_empty_of_isEmpty]
  -- A countable measurable partition of `M` into subsets of chart sources.
  obtain ⟨C, hCm, hCd, hCu, hC⟩ := exists_disjoint_measurableSet_cover_of_mem_nhds (S := univ)
    univ_nonempty isLindelof_univ (fun x : M ↦ (chartAt H x).source)
    (fun x _ ↦ chart_source_mem_nhds H x) (fun x _ ↦ (chartAt H x).open_source.measurableSet)
  choose a _ hCa using hC
  replace hCu : ⋃ n, C n = univ := eq_univ_of_univ_subset hCu
  have key (n) := aemeasurable_encard_and_riemannianVolume_eq_lintegral_encard_of_subset_chart hf
    (hu.inter (hCm n)) (inter_subset_right.trans (hCa n)) fun x hx ↦ hinner x hx.1
  have hsum (y : N) : ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞) =
      ∑' n, ((u ∩ C n ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
    have h := tsum_fiber_iUnion f (fun _ ↦ 1) (fun n ↦ u ∩ C n)
      (fun i j hij ↦ (hCd hij).mono inter_subset_right inter_subset_right) y
    rw [← inter_iUnion, hCu, inter_univ] at h
    simpa only [ENNReal.tsum_set_one] using h
  constructor
  · simp only [hsum]
    exact AEMeasurable.tsum fun n ↦ (key n).1
  · simp only [hsum]
    rw [lintegral_tsum fun n ↦ (key n).1, ← tsum_congr fun n ↦ (key n).2,
      ← measure_iUnion (fun i j hij ↦ (hCd hij).mono inter_subset_right inter_subset_right)
        fun n ↦ hu.inter (hCm n), ← inter_iUnion, hCu, inter_univ]

/-- Let `f` be a `C¹` map whose tangent maps at the points of a measurable set `u` preserve the
inner products. The number of points of `u` in the fibre of `f` over `y` is almost everywhere
measurable in `y` for the Hausdorff measure in the dimension of the source. -/
theorem aemeasurable_encard_inter_fiber_of_inner_mfderiv (hf : ContMDiff I J 1 f)
    {u : Set M} (hu : MeasurableSet u)
    (hinner : ∀ x ∈ u, ∀ v w : TangentSpace I x,
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    AEMeasurable (fun y ↦ ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] :=
  (aemeasurable_encard_and_riemannianVolume_eq_lintegral_encard_of_inner_mfderiv hf hu hinner).1

/-- **The area formula for an isometric immersion** on a measurable set `u`. Let `f` be a `C¹` map
whose tangent maps at the points of `u` preserve the inner products. The Riemannian volume of `u` is
the integral, for the Hausdorff measure in the dimension of `M`, of the number of points of `u` in
the fibre of `f` over `y`. -/
theorem riemannianVolume_eq_lintegral_encard_of_inner_mfderiv (hf : ContMDiff I J 1 f)
    {u : Set M} (hu : MeasurableSet u)
    (hinner : ∀ x ∈ u, ∀ v w : TangentSpace I x,
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    riemannianVolume I M u = ∫⁻ y, ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] :=
  (aemeasurable_encard_and_riemannianVolume_eq_lintegral_encard_of_inner_mfderiv hf hu hinner).2

/-- The number of points in the fibre of an isometric immersion is almost everywhere measurable for
the Hausdorff measure in the dimension of the source. -/
theorem aemeasurable_encard_fiber_of_inner_mfderiv (hf : ContMDiff I J 1 f)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    AEMeasurable (fun y ↦ ((f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] := by
  simpa only [univ_inter] using
    aemeasurable_encard_inter_fiber_of_inner_mfderiv hf .univ fun x _ ↦ hinner x

/-- **Riemannian volume of an immersed manifold.** An isometric immersion `f : M → N` of a manifold
of dimension `k`, that is, a `C¹` map whose tangent maps preserve the inner products, carries the
Riemannian volume of `M` to the normalized `k`-dimensional Hausdorff measure of `N`, weighted by the
number of points of the fibres of `f`. -/
theorem map_riemannianVolume_eq_withDensity_encard_of_inner_mfderiv (hf : ContMDiff I J 1 f)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    (riemannianVolume I M).map f =
      μHE[finrank ℝ E].withDensity fun y ↦ ((f ⁻¹' {y}).encard : ℝ≥0∞) := by
  ext t ht
  rw [Measure.map_apply hf.continuous.measurable ht, withDensity_apply _ ht,
    riemannianVolume_eq_lintegral_encard_of_inner_mfderiv hf
      (ht.preimage hf.continuous.measurable) fun x _ ↦ hinner x,
    ← lintegral_indicator ht]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ t
  · rw [indicator_of_mem hy, inter_eq_right.2]
    intro x hx
    rwa [mem_preimage, mem_singleton_iff.1 hx]
  · rw [indicator_of_notMem hy, show f ⁻¹' t ∩ f ⁻¹' {y} = ∅ from
      eq_empty_of_forall_notMem fun x hx ↦ hy (mem_singleton_iff.1 hx.2 ▸ hx.1)]
    simp

/-- **Riemannian volume of an injectively immersed manifold.** An injective isometric immersion
`f : M → N` of a manifold of dimension `k` carries the Riemannian volume of `M` to the normalized
`k`-dimensional Hausdorff measure on the range of `f`. -/
theorem map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_contMDiff_of_inner_mfderiv
    (hf : ContMDiff I J 1 f) (hinj : Injective f)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    (riemannianVolume I M).map f = μHE[finrank ℝ E].restrict (range f) := by
  -- A Lindelöf manifold modelled on a finite-dimensional space is second countable.
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hr : MeasurableSet (range f) := (isSigmaCompact_range hf.continuous).measurableSet
  rw [map_riemannianVolume_eq_withDensity_encard_of_inner_mfderiv hf hinner,
    ← withDensity_indicator_one hr]
  congr 1
  ext y
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    rw [indicator_of_mem (mem_range_self x), ← image_singleton, preimage_image_eq _ hinj]
    simp
  · rw [indicator_of_notMem hy, preimage_singleton_eq_empty.2 hy]
    simp

end TauCeti
