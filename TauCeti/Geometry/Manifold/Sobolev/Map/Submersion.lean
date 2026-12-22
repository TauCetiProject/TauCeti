/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Submersion
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Sobolev.Map.Atlas

/-!
# Precomposition of Sobolev maps between manifolds with submersions

Let `θ : M' → M` be a `C¹` submersion between manifolds modelled on finite-dimensional real spaces
with Haar `volume`, the source `M'` boundaryless, and let `N` be a boundaryless manifold modelled on
a Banach space. If `f` is in `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap`), then `f ∘ θ` is in
`W^{1,p}_loc(M', N)`; and if `Df` is a weak differential of the continuous map `f`
(`TauCeti.HasWeakMFDerivMap`), then `x ↦ Df (θ x) ∘ dθ_x` is a weak differential of `f ∘ θ`. The
dimensions of `M'` and `M` may differ, `θ` need not be injective, proper or surjective, and no bound
on its derivative is assumed.

* `TauCeti.IsSobolevMap.comp_of_surjective_mfderiv`,
  `TauCeti.HasWeakMFDerivMap.comp_of_surjective_mfderiv`: the statements for a `C^n` map `θ`,
  `1 ≤ n`, with surjective differential at every point.
* `TauCeti.IsSobolevMap.comp_isSubmersion`, `TauCeti.HasWeakMFDerivMap.comp_isSubmersion`: for
  submersions in the sense of Mathlib's chart normal form (`Manifold.IsSubmersion`).
* `TauCeti.IsSobolevMap.comp_isLocalDiffeomorph`,
  `TauCeti.HasWeakMFDerivMap.comp_isLocalDiffeomorph`: for local diffeomorphisms.
* `TauCeti.IsSobolevMap.comp_fst`, `TauCeti.HasWeakMFDerivMap.comp_fst`: on a product `M × M₂`,
  the map `(x, t) ↦ f x` is a member, with weak differential `(v, w) ↦ Df x v`, which vanishes on
  the added variable.

The weak differential is only defined up to null sets of `M`; the formula for `f ∘ θ` makes sense
because `θ` pulls null sets back to null sets (`Manifold.IsSubmersion.isNullSet_preimage`). The
argument gives no statement for smooth maps of deficient rank.

Near a point `x`, the representative of `f ∘ θ` is the representative of `f` in the preferred charts
at `θ x` and `f (θ x)` precomposed with the representative of `θ`, a `C¹` map of open subsets of the
models with surjective derivative. The Euclidean pullback
(`TauCeti.MemW1pLoc.comp_contDiffOn_of_surjective_fderiv`,
`TauCeti.HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv`) applies there, and the independence
of the atlas brings the result back to the preferred charts.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016).
-/

public section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E₀ H₀ M' E H M E' H' N : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M'] [ChartedSpace H₀ M']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {θ : M' → M}

section Chart

/-- **A submersion in charts.** Let `θ` be `C¹` with surjective differentials, and `e` a chart of
the maximal atlas of `M'` whose source `θ` maps into the source of the preferred chart at `w`. On
the domain `Ω` of the representative of `f ∘ θ` in `e` and the preferred chart at `f w`, the
representative of `θ` is `C¹`, its derivative is the chart expression of `mfderiv θ` and is
surjective, and it maps `Ω` into the domain of the representative of `f` at `w`. -/
private theorem submersion_extend_comp_extend_symm [FiniteDimensional ℝ E₀]
    [IsManifold I 1 M] (hθ : ContMDiff I₀ I 1 θ)
    (hsurj : ∀ x, Surjective (mfderiv I₀ I θ x)) (w : M) {e : OpenPartialHomeomorph M' H₀}
    (he : e ∈ IsManifold.maximalAtlas I₀ 1 M') (hew : MapsTo θ e.source (chartAt H w).source)
    {Ω : Opens E₀} (hΩ : (Ω : Set E₀) ⊆ (e.extend I₀).target ∩
      (e.extend I₀).symm ⁻¹' ((f ∘ θ) ⁻¹' (chartAt H' (f w)).source)) :
    ContDiffOn ℝ 1 (extChartAt I w ∘ θ ∘ (e.extend I₀).symm) Ω ∧
      (∀ y ∈ Ω, fderiv ℝ (extChartAt I w ∘ θ ∘ (e.extend I₀).symm) y =
        chartTangentHom I₀ I e (chartAt H w) θ (fun x ↦ mfderiv I₀ I θ x) y) ∧
      (∀ y ∈ Ω, Surjective (fderiv ℝ (extChartAt I w ∘ θ ∘ (e.extend I₀).symm) y)) ∧
      MapsTo (extChartAt I w ∘ θ ∘ (e.extend I₀).symm) Ω (chartDomain I J f w) := by
  set Θ := extChartAt I w ∘ θ ∘ (e.extend I₀).symm
  have hφ := IsManifold.chart_mem_maximalAtlas (I := I) (n := 1) w
  have hmem {y : E₀} (hy : y ∈ Ω) : θ ((e.extend I₀).symm y) ∈ (chartAt H w).source :=
    hew (e.extend_source (I := I₀) ▸ (e.extend I₀).map_target (hΩ hy).1)
  have hC1 : ContDiffOn ℝ 1 Θ Ω :=
    (e.contDiffOn_extend_comp he hφ (hθ.contMDiffOn (s := univ))).mono fun y hy ↦
      ⟨(hΩ hy).1, mem_univ _, hmem hy⟩
  have hint {y : E₀} (hy : y ∈ Ω) : y ∈ interior (e.extend I₀).target :=
    interior_maximal (hΩ.trans inter_subset_left) Ω.isOpen hy
  have hfd (y : E₀) (hy : y ∈ Ω) : fderiv ℝ Θ y =
      chartTangentHom I₀ I e (chartAt H w) θ (fun x ↦ mfderiv I₀ I θ x) y :=
    (chartTangentHom_mfderiv he hφ (hint hy) (hmem hy) (hθ.mdifferentiableAt one_ne_zero)).symm
  have hs (y : E₀) (hy : y ∈ Ω) : Surjective (fderiv ℝ Θ y) := by
    rw [hfd y hy, chartTangentHom_apply]
    exact (isInvertible_mvfderiv_extend hφ (hmem hy)).bijective.surjective.comp
      ((hsurj _).comp ((isInvertible_mfderivWithin_extend_symm he
        (hΩ hy).1).bijective.surjective.comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.surjective))
  refine ⟨hC1, hfd, hs, fun y hy ↦ ?_⟩
  -- The image of `Ω` is a neighbourhood of each of its points, so it lies in the interior.
  let A : E₀ →L[ℝ] E := fderiv ℝ Θ y
  have : FiniteDimensional ℝ E := Module.Finite.of_surjective A.toLinearMap (hs y hy)
  have := FiniteDimensional.completeSpace ℝ E₀
  have := FiniteDimensional.completeSpace ℝ E
  have hCy := hC1.contDiffAt (Ω.isOpen.mem_nhds hy)
  have hstrict := hCy.hasStrictFDerivAt_fderiv one_ne_zero
  rw [SetLike.mem_coe, mem_chartDomain, mem_interior_iff_mem_nhds,
    ← hstrict.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (hs y hy))]
  refine Filter.mem_of_superset (Filter.image_mem_map (Ω.isOpen.mem_nhds hy)) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzw : θ ((e.extend I₀).symm z) ∈ (extChartAt I w).source := by
    rw [extChartAt_source]; exact hmem hz
  refine ⟨(extChartAt I w).map_source hzw, ?_⟩
  have hzl : (extChartAt I w).symm (Θ z) = θ ((e.extend I₀).symm z) :=
    (extChartAt I w).left_inv hzw
  rw [mem_preimage, mem_preimage, hzl, extChartAt_source]
  exact (hΩ hz).2

/-- Every point `x` of `M'` lies in a chart of the maximal atlas whose source `θ` maps into the
source of the preferred chart at `θ x`. -/
private theorem exists_mem_maximalAtlas_mapsTo [IsManifold I₀ 1 M'] (hθ : Continuous θ) (x : M') :
    ∃ e ∈ IsManifold.maximalAtlas I₀ 1 M', x ∈ e.source ∧
      MapsTo θ e.source (chartAt H (θ x)).source := by
  have hU := (chartAt H (θ x)).open_source.preimage hθ
  refine ⟨(chartAt H₀ x).restr (θ ⁻¹' (chartAt H (θ x)).source),
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hU, ?_, fun z hz ↦ ?_⟩
  · simp [hU.interior_eq]
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq] at hz
    exact hz.2

end Chart

variable [I₀.Boundaryless] [MeasureSpace E₀] [FiniteDimensional ℝ E₀] [BorelSpace E₀]
  [(volume : Measure E₀).IsAddHaarMeasure] [IsManifold I₀ 1 M']
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M]
  [J.Boundaryless] [IsManifold J 1 N] {n : ℕ∞ω} {p : ℝ≥0∞}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-! ### Maps with surjective differential -/

/-- **Precomposition with a submersion.** If `f` is in `W^{1,p}_loc(M, N)` and `θ : M' → M` is
`C^n`, `1 ≤ n`, with surjective differential at every point, then `f ∘ θ` is in
`W^{1,p}_loc(M', N)`. -/
theorem IsSobolevMap.comp_of_surjective_mfderiv (hf : IsSobolevMap I J p f)
    (hθ : ContMDiff I₀ I n θ) (hn : 1 ≤ n) (hsurj : ∀ x, Surjective (mfderiv I₀ I θ x)) :
    IsSobolevMap I₀ J p (f ∘ θ) := by
  replace hθ := hθ.of_le hn
  have hc := hf.continuous.comp hθ.continuous
  -- If `M'` is empty there is nothing to test; otherwise the models are finite-dimensional and
  -- complete.
  rcases isEmpty_or_nonempty M' with hM | ⟨⟨x₀⟩⟩
  · exact isSobolevMap_iff.2 ⟨hc, fun x ↦ (hM.false x).elim⟩
  have : CompleteSpace E' := (hf.memW1pLoc (θ x₀)).completeSpace
  let A : E₀ →L[ℝ] E := mfderiv I₀ I θ x₀
  have : FiniteDimensional ℝ E := Module.Finite.of_surjective A.toLinearMap (hsurj x₀)
  refine isSobolevMap_iff_forall_mem_maximalAtlas.2 ⟨hc, fun e₂ he₂ e₂' he₂' ↦
    memW1pLoc_extend_comp_extend_symm_of_forall_exists hc he₂ he₂' fun x _ ↦ ?_⟩
  obtain ⟨e, he, hxe, hmaps⟩ := exists_mem_maximalAtlas_mapsTo (I₀ := I₀) (H := H) hθ.continuous x
  refine ⟨e, he, chartAt H' (f (θ x)), IsManifold.chart_mem_maximalAtlas _, hxe,
    mem_chart_source H' _, ?_⟩
  obtain ⟨hC1, -, hs, hΩ⟩ := submersion_extend_comp_extend_symm (f := f) (J := J) hθ hsurj
    (θ x) he hmaps (Ω := ⟨_, isOpen_interior⟩) interior_subset
  refine ((hf.memW1pLoc (θ x)).comp_contDiffOn_of_surjective_fderiv hC1 hs hΩ).congr fun y hy ↦ ?_
  simp only [writtenInExtChartAt, comp_apply]
  rw [(extChartAt I (θ x)).left_inv]
  · rfl
  · rw [extChartAt_source]
    exact hmaps (e.extend_source (I := I₀) ▸ (e.extend I₀).map_target (interior_subset hy).1)

/-- **The chain rule along a submersion.** If `Df` is a weak differential of the continuous map `f`
and `θ : M' → M` is `C^n`, `1 ≤ n`, with surjective differential at every point, then
`x ↦ Df (θ x) ∘ dθ_x` is a weak differential of `f ∘ θ`. -/
theorem HasWeakMFDerivMap.comp_of_surjective_mfderiv (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f) (hθ : ContMDiff I₀ I n θ) (hn : 1 ≤ n)
    (hsurj : ∀ x, Surjective (mfderiv I₀ I θ x)) :
    HasWeakMFDerivMap I₀ J (f ∘ θ) fun x ↦ (Df (θ x)).comp (mfderiv I₀ I θ x) := by
  replace hθ := hθ.of_le hn
  have hc := hf.comp hθ.continuous
  -- If `M'` is empty there is nothing to test; otherwise the models are finite-dimensional and
  -- complete.
  rcases isEmpty_or_nonempty M' with hM | ⟨⟨x₀⟩⟩
  · exact hasWeakMFDerivMap_iff.2 fun x ↦ (hM.false x).elim
  have : CompleteSpace E' := (hasWeakMFDerivMap_iff.1 h (θ x₀)).completeSpace
  let A : E₀ →L[ℝ] E := mfderiv I₀ I θ x₀
  have : FiniteDimensional ℝ E := Module.Finite.of_surjective A.toLinearMap (hsurj x₀)
  refine (hasWeakMFDerivMap_iff_forall_mem_maximalAtlas hc).2 fun e₂ he₂ e₂' he₂' ↦
    hasWeakFDerivOn_extend_comp_extend_symm_of_forall_exists hc he₂ he₂' fun x _ ↦ ?_
  obtain ⟨e, he, hxe, hmaps⟩ := exists_mem_maximalAtlas_mapsTo (I₀ := I₀) (H := H) hθ.continuous x
  refine ⟨e, he, chartAt H' (f (θ x)), IsManifold.chart_mem_maximalAtlas _, hxe,
    mem_chart_source H' _, ?_⟩
  obtain ⟨hC1, hfd, hs, hΩ⟩ := submersion_extend_comp_extend_symm (f := f) (J := J) hθ hsurj
    (θ x) he hmaps (Ω := ⟨_, isOpen_interior⟩) interior_subset
  have hsrc {y : E₀} (hy : y ∈ interior ((e.extend I₀).target ∩
      (e.extend I₀).symm ⁻¹' ((f ∘ θ) ⁻¹' (chartAt H' (f (θ x))).source))) :
      θ ((e.extend I₀).symm y) ∈ (chartAt H (θ x)).source :=
    hmaps (e.extend_source (I := I₀) ▸ (e.extend I₀).map_target (interior_subset hy).1)
  refine (((hasWeakMFDerivMap_iff.1 h (θ x)).comp_contDiffOn_of_surjective_fderiv hC1 hs
    hΩ).congr_ae ?_).congr_ae_deriv ?_
  · refine ae_restrict_of_forall_mem isOpen_interior.measurableSet fun y hy ↦ ?_
    simp only [writtenInExtChartAt, comp_apply]
    rw [(extChartAt I (θ x)).left_inv (by rw [extChartAt_source]; exact hsrc hy)]
    rfl
  · refine ae_restrict_of_forall_mem isOpen_interior.measurableSet fun y hy ↦ ?_
    refine (congrArg _ (hfd y hy)).trans ?_
    exact chartTangentHom_comp_chartTangentHom (IsManifold.chart_mem_maximalAtlas (θ x)) e
      (chartAt H' (f (θ x))) Df (fun x ↦ mfderiv I₀ I θ x) (hsrc hy)

/-! ### Submersions and local diffeomorphisms -/

/-- **Precomposition with a submersion.** If `f` is in `W^{1,p}_loc(M, N)` and `θ : M' → M` is a
`C^n` submersion, `1 ≤ n`, then `f ∘ θ` is in `W^{1,p}_loc(M', N)`. -/
theorem IsSobolevMap.comp_isSubmersion (hf : IsSobolevMap I J p f)
    (hθ : Manifold.IsSubmersion I₀ I n θ) (hn : 1 ≤ n) : IsSobolevMap I₀ J p (f ∘ θ) :=
  hf.comp_of_surjective_mfderiv hθ.contMDiff hn
    (hθ.surjective_mfderiv (zero_lt_one.trans_le hn).ne')

/-- **The chain rule along a submersion.** If `Df` is a weak differential of the continuous map `f`
and `θ : M' → M` is a `C^n` submersion, `1 ≤ n`, then `x ↦ Df (θ x) ∘ dθ_x` is a weak differential
of `f ∘ θ`. -/
theorem HasWeakMFDerivMap.comp_isSubmersion (h : HasWeakMFDerivMap I J f Df) (hf : Continuous f)
    (hθ : Manifold.IsSubmersion I₀ I n θ) (hn : 1 ≤ n) :
    HasWeakMFDerivMap I₀ J (f ∘ θ) fun x ↦ (Df (θ x)).comp (mfderiv I₀ I θ x) :=
  h.comp_of_surjective_mfderiv hf hθ.contMDiff hn
    (hθ.surjective_mfderiv (zero_lt_one.trans_le hn).ne')

/-- **Precomposition with a local diffeomorphism.** If `f` is in `W^{1,p}_loc(M, N)` and
`θ : M' → M` is a `C^n` local diffeomorphism, `1 ≤ n`, then `f ∘ θ` is in `W^{1,p}_loc(M', N)`. -/
theorem IsSobolevMap.comp_isLocalDiffeomorph (hf : IsSobolevMap I J p f)
    (hθ : IsLocalDiffeomorph I₀ I n θ) (hn : 1 ≤ n) : IsSobolevMap I₀ J p (f ∘ θ) :=
  hf.comp_of_surjective_mfderiv hθ.contMDiff hn fun x ↦ by
    rw [← (hθ x).mfderivToContinuousLinearEquiv_coe (zero_lt_one.trans_le hn).ne']
    exact ContinuousLinearEquiv.surjective _

/-- **The chain rule along a local diffeomorphism.** If `Df` is a weak differential of the
continuous map `f` and `θ : M' → M` is a `C^n` local diffeomorphism, `1 ≤ n`, then
`x ↦ Df (θ x) ∘ dθ_x` is a weak differential of `f ∘ θ`. -/
theorem HasWeakMFDerivMap.comp_isLocalDiffeomorph (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f) (hθ : IsLocalDiffeomorph I₀ I n θ) (hn : 1 ≤ n) :
    HasWeakMFDerivMap I₀ J (f ∘ θ) fun x ↦ (Df (θ x)).comp (mfderiv I₀ I θ x) :=
  h.comp_of_surjective_mfderiv hf hθ.contMDiff hn fun x ↦ by
    rw [← (hθ x).mfderivToContinuousLinearEquiv_coe (zero_lt_one.trans_le hn).ne']
    exact ContinuousLinearEquiv.surjective _

/-! ### Projections -/

section Projection

variable {E₂ H₂ M₂ : Type*} [I.Boundaryless] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasureSpace E₂]
  [BorelSpace E₂] [(volume : Measure E₂).IsAddHaarMeasure] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ 1 M₂]

/-- **Pullback along a projection.** If `f` is in `W^{1,p}_loc(M, N)`, then `(x, t) ↦ f x` is in
`W^{1,p}_loc(M × M₂, N)`. -/
theorem IsSobolevMap.comp_fst (hf : IsSobolevMap I J p f) :
    IsSobolevMap (I.prod I₂) J p fun x : M × M₂ ↦ f x.1 :=
  have : (volume : Measure (E × E₂)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure E).prod (volume : Measure E₂)).IsAddHaarMeasure
  hf.comp_of_surjective_mfderiv (n := 1) contMDiff_fst le_rfl fun x ↦ by
    rw [mfderiv_fst]
    exact Prod.fst_surjective

/-- **The weak differential of a pullback along a projection.** If `Df` is a weak differential of
the continuous map `f`, then `(v, w) ↦ Df x v` is a weak differential of `(x, t) ↦ f x` on
`M × M₂`; it vanishes on the added variable. -/
theorem HasWeakMFDerivMap.comp_fst (h : HasWeakMFDerivMap I J f Df) (hf : Continuous f) :
    HasWeakMFDerivMap (I.prod I₂) J (fun x : M × M₂ ↦ f x.1) fun x ↦
      (Df x.1).comp (ContinuousLinearMap.fst ℝ (TangentSpace I x.1) (TangentSpace I₂ x.2)) := by
  have : (volume : Measure (E × E₂)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure E).prod (volume : Measure E₂)).IsAddHaarMeasure
  have hθ := h.comp_of_surjective_mfderiv (θ := (Prod.fst : M × M₂ → M)) (I₀ := I.prod I₂) (n := 1)
    hf contMDiff_fst le_rfl fun x ↦ by
      rw [mfderiv_fst]
      exact Prod.fst_surjective
  simp only [mfderiv_fst] at hθ
  exact hθ

end Projection

end TauCeti
