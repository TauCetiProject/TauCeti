/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.SubsetLipschitz
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Integral.FiberCardinality

/-!
# Riemannian volume and Hausdorff measure of an immersed manifold

Let `f : M → N` be a `C¹` map between Riemannian manifolds whose tangent maps preserve the inner
products: an isometric immersion. If `M` has dimension `k`, then `f` carries the Riemannian volume
of `M` to the normalized `k`-dimensional Hausdorff measure of `N`, for the Riemannian distance of
`N`, weighted by the number of points of the fibres of `f`
(`TauCeti.map_riemannianVolume_eq_withDensity_encard`). For an injective `f` the image measure is
the Hausdorff measure on the range of `f`
(`TauCeti.map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_contMDiff`).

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
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [EMetricSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [MeasurableSpace N] [BorelSpace N] {f : M → N}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [FiniteDimensional ℝ F] [IsManifold J 1 N] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] [MeasurableSpace N]
  [BorelSpace N] in
/-- Composition with a map `f` whose tangent map preserves the inner products does not change the
Riemannian Jacobian. -/
theorem riemannianJacobian_comp_of_inner_mfderiv {P ι : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ P) {g : P → M} {y : P}
    (hf : MDifferentiableAt I J f (g y)) (hg : MDifferentiableAt 𝓘(ℝ, P) I g y)
    (hinner : ∀ v w : TangentSpace I (g y),
      ⟪mfderiv I J f (g y) v, mfderiv I J f (g y) w⟫_ℝ = ⟪v, w⟫_ℝ) :
    riemannianJacobian (I := J) b (f ∘ g) y = riemannianJacobian (I := I) b g y := by
  simp only [riemannianJacobian_eq_sqrt_det_gram]
  congr 2
  ext i j
  rw [Matrix.gram_apply, Matrix.gram_apply, mfderiv_comp y hf hg]
  exact hinner _ _

/-- The area formula for an isometric immersion on a measurable subset `u` of a chart source. -/
private theorem riemannianVolume_eq_lintegral_encard_of_subset_chart (hf : ContMDiff I J 1 f)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {α : M} {u : Set M} (hu : MeasurableSet u) (huα : u ⊆ (chartAt H α).source) :
    AEMeasurable (fun y ↦ ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] ∧
      riemannianVolume I M u = ∫⁻ y, ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] := by
  -- Parametrize `u` by `g = e⁻¹ ∘ L` on `s = L⁻¹ (e '' u)`, where `e` is the chart at `α` and `L`
  -- is a linear isomorphism from a Euclidean space.
  let P := EuclideanSpace ℝ (Fin (finrank ℝ E))
  have hP : finrank ℝ P = finrank ℝ E := finrank_euclideanSpace_fin
  let L : P ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let e := extChartAt I α
  let g : P → M := e.symm ∘ L
  let O : Set P := L ⁻¹' e.target
  let s : Set P := L ⁻¹' (e '' u)
  have hue : u ⊆ e.source := by rwa [extChartAt_source]
  have hO : IsOpen O := (isOpen_extChartAt_target α).preimage L.continuous
  have hsO : s ⊆ O := by
    rintro y ⟨z, hz, hzy⟩
    exact mem_preimage.2 (hzy ▸ e.map_source (hue hz))
  have hs : MeasurableSet s := by
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact (hu.image_extChartAt α hue).preimage L.continuous.measurable
  have hgs : g '' s = u := by
    rw [image_comp, image_preimage_eq _ L.surjective]
    exact e.symm_image_image_of_subset_source hue
  have hginj : InjOn g s := fun y hy y' hy' h ↦
    L.injective (e.symm.injOn (hsO hy) (hsO hy') h)
  have hg : ContMDiffOn 𝓘(ℝ, P) I 1 g O := (contMDiffOn_extChartAt_symm α).comp
    L.contDiff.contMDiff.contMDiffOn fun y hy ↦ hy
  have hgd {y : P} (hy : y ∈ O) : MDifferentiableAt 𝓘(ℝ, P) I g y :=
    (hg.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have : IsContinuousRiemannianBundle P (fun x : P ↦ TangentSpace 𝓘(ℝ, P) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, P)) (n := 1)
  have hfg : LocallyLipschitzOn O (f ∘ g) :=
    (hf.comp_contMDiffOn hg).locallyLipschitzOn_of_isOpen hO
  -- The fibres of `f` in `u` are those of `f ∘ g` in `s`.
  have hfib (y : N) : (s ∩ (f ∘ g) ⁻¹' {y}).encard = (u ∩ f ⁻¹' {y}).encard := by
    rw [← (hginj.mono inter_subset_left).encard_image, preimage_comp,
      image_inter_preimage, hgs]
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  constructor
  · have h := hfg.aemeasurable_tsum_fiber_of_isOpen (I := J) hO hs.nullMeasurableSet hsO
      (w := fun _ ↦ 1) aemeasurable_const
    simpa only [ENNReal.tsum_set_one, hfib, hP] using h
  have hvol := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := I)
    (by simp) hs hginj (fun y hy ↦ hgd (hsO hy)) (fun _ ↦ 1)
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one, b.addHaar_eq_volume, hgs] at hvol
  have harea := b.lintegral_riemannianJacobian_eq_lintegral_encard (I := J) hO hfg
    hs.nullMeasurableSet hsO
  simp only [hfib, finrank_euclideanSpace_fin] at harea
  rw [hvol, ← harea]
  exact setLIntegral_congr_fun hs fun y hy ↦ congrArg ENNReal.ofReal
    (riemannianJacobian_comp_of_inner_mfderiv b.toBasis (hf.mdifferentiableAt one_ne_zero)
      (hgd (hsO hy)) (hinner (g y))).symm

/-- The area formula for an isometric immersion on a measurable set. -/
private theorem riemannianVolume_eq_lintegral_encard (hf : ContMDiff I J 1 f)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {u : Set M} (hu : MeasurableSet u) :
    AEMeasurable (fun y ↦ ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] ∧
      riemannianVolume I M u = ∫⁻ y, ((u ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] := by
  rcases isEmpty_or_nonempty M with hM | hM
  · simp [Set.eq_empty_of_isEmpty]
  -- A countable measurable partition of `M` into subsets of chart sources.
  obtain ⟨t, ht, htu⟩ := countable_cover_nhds fun x : M ↦ chart_source_mem_nhds H x
  have htne : t.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (htu ▸ mem_univ (Classical.arbitrary M))
    exact ⟨x, hx⟩
  obtain ⟨a, ha⟩ := ht.exists_eq_range htne
  let C : ℕ → Set M := disjointed fun n ↦ (chartAt H (a n)).source
  have hCm (n) : MeasurableSet (C n) :=
    .disjointed (fun n ↦ (chartAt H (a n)).open_source.measurableSet) n
  have hCa (n) : C n ⊆ (chartAt H (a n)).source := disjointed_subset _ n
  have hCd : Pairwise (Disjoint on C) := disjoint_disjointed _
  have hCu : ⋃ n, C n = univ := by
    refine iUnion_disjointed.trans (eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htu ▸ mem_univ x)
    obtain ⟨n, rfl⟩ := ha ▸ hy
    exact mem_iUnion.2 ⟨n, hxy⟩
  have key (n) := riemannianVolume_eq_lintegral_encard_of_subset_chart hf hinner
    (hu.inter (hCm n)) (inter_subset_right.trans (hCa n))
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

/-- The number of points in the fibre of an isometric immersion is almost everywhere measurable for
the Hausdorff measure in the dimension of the source. -/
theorem aemeasurable_encard_fiber_of_inner_mfderiv (hf : ContMDiff I J 1 f)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    AEMeasurable (fun y ↦ ((f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] := by
  simpa only [univ_inter] using (riemannianVolume_eq_lintegral_encard hf hinner .univ).1

/-- **Riemannian volume of an immersed manifold.** An isometric immersion `f : M → N` of a manifold
of dimension `k`, that is, a `C¹` map whose tangent maps preserve the inner products, carries the
Riemannian volume of `M` to the normalized `k`-dimensional Hausdorff measure of `N`, weighted by the
number of points of the fibres of `f`. -/
theorem map_riemannianVolume_eq_withDensity_encard (hf : ContMDiff I J 1 f)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    (riemannianVolume I M).map f =
      μHE[finrank ℝ E].withDensity fun y ↦ ((f ⁻¹' {y}).encard : ℝ≥0∞) := by
  ext t ht
  rw [Measure.map_apply hf.continuous.measurable ht, withDensity_apply _ ht,
    (riemannianVolume_eq_lintegral_encard hf hinner (ht.preimage hf.continuous.measurable)).2,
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
theorem map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_contMDiff
    (hf : ContMDiff I J 1 f) (hinj : Injective f)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    (riemannianVolume I M).map f = μHE[finrank ℝ E].restrict (range f) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hr : MeasurableSet (range f) := (isSigmaCompact_range hf.continuous).measurableSet
  rw [map_riemannianVolume_eq_withDensity_encard hf hinner, ← withDensity_indicator_one hr]
  congr 1
  ext y
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    rw [indicator_of_mem (mem_range_self x), ← image_singleton, preimage_image_eq _ hinj]
    simp
  · rw [indicator_of_notMem hy, preimage_singleton_eq_empty.2 hy]
    simp

end TauCeti
