/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChangeOfVariables
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Sobolev.Map.ChartChange

/-!
# Independence of the atlas for Sobolev maps between manifolds

A map `f : M → N` is in `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap I J p f`) when it is continuous
and its representatives in the preferred charts are in the Euclidean class `TauCeti.MemW1pLoc p`.
For boundaryless `C¹` manifolds `M` and `N`, with `M` modelled on a finite-dimensional space and
`N` on a normed space, this file shows that the preferred charts play no special role: the
representative `e'.extend J ∘ f ∘ (e.extend I).symm` of a member, in any chart `e` of the `C¹`
maximal atlas of `M` and any chart `e'` of the `C¹` maximal atlas of `N`, is in the Euclidean class
on the open part of the target of `e.extend I` that `f` maps into the source of `e'`.

* `TauCeti.isSobolevMap_iff_forall_mem_maximalAtlas`: membership is continuity together with the
  Euclidean condition in every pair of charts of the maximal atlases.
* `TauCeti.isSobolevMap_iff_of_iUnion_source_eq_univ`: it suffices to test every pair of charts
  from two families of charts of the maximal atlases whose sources cover `M` and `N`.

Changing the chart of `N` composes a continuous representative with a `C¹` transition map, which
preserves the Euclidean class with no bound on its derivative (`TauCeti.memW1pLoc_extend_comp`
along `id : N → N`, from `TauCeti.MemW1pLoc.contDiffOn_comp`). Changing the chart of `M`
precomposes with a `C¹` transition map with invertible derivative
(`TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`). Both steps are made on the overlaps of the charts
and glued by the locality of the Euclidean class
(`TauCeti.memW1pLoc_iff_locally`), as for functions on a manifold
(`TauCeti.memW1pLocM_iff_forall_mem_maximalAtlas`).

Both manifolds are assumed boundaryless. The target transition maps are then `C¹` on open sets,
as the chain rule requires, and since `f` is continuous the sets on which the representatives are
read are open. Completeness of the model of `N` is assumed only for the locality in charts
(`TauCeti.memW1pLoc_extend_comp_extend_symm_of_forall_exists`), where there may be no point to
test. In the other results a representative in the Euclidean class supplies it.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {p : ℝ≥0∞} {e₁ e₂ : OpenPartialHomeomorph M H}
  {e₁' e₂' : OpenPartialHomeomorph N H'}

/-- **Change of charts.** Let `f` be continuous. If the representative of `f` in charts `e₁` of `M`
and `e₁'` of `N` of the `C¹` maximal atlases is in the Euclidean class `W^{1,p}_loc` on the
interior of the set where it is defined (the set itself, as `f` is continuous), then the
representative in any other charts `e₂` and `e₂'` of the maximal atlases is in the Euclidean class
on the part of the target of `e₂.extend I` that corresponds to points of the source of `e₁` that
`f` maps into the sources of `e₁'` and `e₂'`. -/
theorem memW1pLoc_extend_comp_extend_symm_of_mem_maximalAtlas (hf : Continuous f)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I 1 M) (he₂ : e₂ ∈ IsManifold.maximalAtlas I 1 M)
    (he₁' : e₁' ∈ IsManifold.maximalAtlas J 1 N) (he₂' : e₂' ∈ IsManifold.maximalAtlas J 1 N)
    (h : MemW1pLoc p ⟨interior ((e₁.extend I).target ∩
        (e₁.extend I).symm ⁻¹' (f ⁻¹' e₁'.source)), isOpen_interior⟩
      (e₁'.extend J ∘ f ∘ (e₁.extend I).symm)) :
    MemW1pLoc p ⟨(e₂.extend I).target ∩
        (e₂.extend I).symm ⁻¹' (e₁.source ∩ f ⁻¹' (e₁'.source ∩ e₂'.source)),
        e₂.isOpen_extend_target_inter_preimage
          (e₁.open_source.inter ((e₁'.open_source.inter e₂'.open_source).preimage hf))⟩
      (e₂'.extend J ∘ f ∘ (e₂.extend I).symm) := by
  have := h.completeSpace
  have hΩ₁ := e₁.isOpen_extend_target_inter_preimage (I := I)
    ((e₁'.open_source.inter e₂'.open_source).preimage hf)
  have hΩ₂ := e₂.isOpen_extend_target_inter_preimage (I := I)
    (e₁.open_source.inter ((e₁'.open_source.inter e₂'.open_source).preimage hf))
  -- Change the chart of `N`, on the part of the target of `e₁.extend I` that `f` maps into the
  -- sources of both `e₁'` and `e₂'`, by the postcomposition in charts along `id : N → N`. This
  -- part is open, so it lies in the domain of `h`.
  have h₁ : MemW1pLoc p ⟨_, hΩ₁⟩ (e₂'.extend J ∘ f ∘ (e₁.extend I).symm) := by
    have hle : (e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' (f ⁻¹' (e₁'.source ∩ e₂'.source)) ⊆
        interior ((e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' (f ⁻¹' e₁'.source)) :=
      interior_maximal (fun y hy ↦ ⟨hy.1, hy.2.1⟩) hΩ₁
    exact memW1pLoc_extend_comp he₁' he₂' contMDiffOn_id isOpen_univ
      (h.mono (Ω' := ⟨_, hΩ₁⟩) hle)
      ((ContinuousOn.extend_comp_extend_symm (s := univ) hf.continuousOn e₁ e₁').mono
        fun y hy ↦ ⟨hy.1, mem_univ _, hy.2.1⟩)
      fun y hy ↦ ⟨hy.2.1, mem_univ _, hy.2.2⟩
  -- Change the chart of `M`, along the transition map `e₁.extend I ∘ (e₂.extend I).symm`, whose
  -- derivative is invertible on the open set `hΩ₂`.
  have hsub : (e₂.extend I).target ∩
      (e₂.extend I).symm ⁻¹' (e₁.source ∩ f ⁻¹' (e₁'.source ∩ e₂'.source)) ⊆
      (e₂.extend I).target ∩ (e₂.extend I).symm ⁻¹' e₁.source := fun y hy ↦ ⟨hy.1, hy.2.1⟩
  refine (h₁.comp_contDiffOn_diffeo (Ω' := ⟨_, hΩ₂⟩)
    ((I.contDiffOn_extend_comp_extend_symm he₂ he₁).mono hsub)
    (fun y hy ↦ I.det_fderiv_extendCoordChange_ne_zero one_ne_zero he₂ he₁
      (interior_maximal hsub hΩ₂ hy)) (e₁.mapsTo_extend_comp fun _ hy ↦ hy.2)).congr fun y hy ↦ ?_
  simp only [Function.comp_apply, e₁.extend_left_inv hy.2.1]

/-- **Locality in charts.** Let `f` be continuous, and `e₂`, `e₂'` charts of the `C¹` maximal
atlases of `M` and `N`. If every point of the source of `e₂` that `f` maps into the source of `e₂'`
lies in the source of a chart `e₁` of the maximal atlas of `M`, with its image in the source of a
chart `e₁'` of the maximal atlas of `N`, such that the representative of `f` in `e₁` and `e₁'` is in
the Euclidean class `W^{1,p}_loc`, then so is the representative of `f` in `e₂` and `e₂'`. -/
theorem memW1pLoc_extend_comp_extend_symm_of_forall_exists [CompleteSpace E'] (hf : Continuous f)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I 1 M) (he₂' : e₂' ∈ IsManifold.maximalAtlas J 1 N)
    (h : ∀ x ∈ e₂.source ∩ f ⁻¹' e₂'.source,
      ∃ e₁ ∈ IsManifold.maximalAtlas I 1 M, ∃ e₁' ∈ IsManifold.maximalAtlas J 1 N,
        x ∈ e₁.source ∧ f x ∈ e₁'.source ∧ MemW1pLoc p ⟨interior ((e₁.extend I).target ∩
          (e₁.extend I).symm ⁻¹' (f ⁻¹' e₁'.source)), isOpen_interior⟩
          (e₁'.extend J ∘ f ∘ (e₁.extend I).symm)) :
    MemW1pLoc p ⟨interior ((e₂.extend I).target ∩
        (e₂.extend I).symm ⁻¹' (f ⁻¹' e₂'.source)), isOpen_interior⟩
      (e₂'.extend J ∘ f ∘ (e₂.extend I).symm) := by
  refine memW1pLoc_iff_locally.2 fun y hy ↦ ?_
  have hy' := interior_subset hy
  obtain ⟨e₁, he₁, e₁', he₁', hx, hfx, h₁⟩ :=
    h _ ⟨e₂.extend_source (I := I) ▸ (e₂.extend I).map_target hy'.1, hy'.2⟩
  have hΩ₂ := e₂.isOpen_extend_target_inter_preimage (I := I)
    (e₁.open_source.inter ((e₁'.open_source.inter e₂'.open_source).preimage hf))
  exact ⟨⟨_, hΩ₂⟩, ⟨hy'.1, hx, hfx, hy'.2⟩, interior_maximal (fun z hz ↦ ⟨hz.1, hz.2.2.2⟩) hΩ₂,
    memW1pLoc_extend_comp_extend_symm_of_mem_maximalAtlas hf he₁ he₂ he₁' he₂' h₁⟩

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- **Independence of the atlas.** A map is in `W^{1,p}_loc(M, N)` exactly when it is continuous
and, for every chart `e` of the `C¹` maximal atlas of `M` and every chart `e'` of the `C¹` maximal
atlas of `N`, its representative `e'.extend J ∘ f ∘ (e.extend I).symm` is in the Euclidean class
`W^{1,p}_loc` on the interior of the part of the target of `e.extend I` that `f` maps into the
source of `e'`. For continuous `f` this set is open, so the interior changes nothing. -/
theorem isSobolevMap_iff_forall_mem_maximalAtlas :
    IsSobolevMap I J p f ↔ Continuous f ∧
      ∀ e ∈ IsManifold.maximalAtlas I 1 M, ∀ e' ∈ IsManifold.maximalAtlas J 1 N,
        MemW1pLoc p ⟨interior ((e.extend I).target ∩ (e.extend I).symm ⁻¹' (f ⁻¹' e'.source)),
          isOpen_interior⟩ (e'.extend J ∘ f ∘ (e.extend I).symm) := by
  -- `chartDomain I J f x` and `writtenInExtChartAt I J x f` are the domain and the representative
  -- for the charts `chartAt H x` and `chartAt H' (f x)`, since `extChartAt I x` is by definition
  -- `(chartAt H x).extend I`.
  have hchart (x : M) : MemW1pLoc p (chartDomain I J f x) (writtenInExtChartAt I J x f) ↔
      MemW1pLoc p ⟨interior (((chartAt H x).extend I).target ∩
        ((chartAt H x).extend I).symm ⁻¹' (f ⁻¹' (chartAt H' (f x)).source)), isOpen_interior⟩
        ((chartAt H' (f x)).extend J ∘ f ∘ ((chartAt H x).extend I).symm) := by
    rw [show chartDomain I J f x = ⟨_, isOpen_interior⟩ from Opens.ext coe_chartDomain]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_source]
  refine isSobolevMap_iff.trans <| and_congr_right fun hc ↦ ⟨fun hf e he e' he' ↦ ?_,
    fun h x ↦ (hchart x).2 <|
      h _ (IsManifold.chart_mem_maximalAtlas x) _ (IsManifold.chart_mem_maximalAtlas (f x))⟩
  -- The chart `e` gives a point of `M`, where the representative of `f` supplies completeness.
  have := (hf (e.symm (I.symm 0))).completeSpace
  exact memW1pLoc_extend_comp_extend_symm_of_forall_exists hc he he' fun x _ ↦
    ⟨chartAt H x, IsManifold.chart_mem_maximalAtlas x, chartAt H' (f x),
      IsManifold.chart_mem_maximalAtlas (f x), mem_chart_source H x, mem_chart_source H' (f x),
      (hchart x).1 (hf x)⟩

/-- The representative of a member of `W^{1,p}_loc(M, N)` in any charts `e` and `e'` of the `C¹`
maximal atlases of `M` and `N` is in the Euclidean class `W^{1,p}_loc` on the interior of the part
of the target of `e.extend I` that `f` maps into the source of `e'`. -/
theorem IsSobolevMap.memW1pLoc_extend_comp_extend_symm (hf : IsSobolevMap I J p f)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    {e' : OpenPartialHomeomorph N H'} (he' : e' ∈ IsManifold.maximalAtlas J 1 N) :
    MemW1pLoc p ⟨interior ((e.extend I).target ∩ (e.extend I).symm ⁻¹' (f ⁻¹' e'.source)),
      isOpen_interior⟩ (e'.extend J ∘ f ∘ (e.extend I).symm) :=
  (isSobolevMap_iff_forall_mem_maximalAtlas.1 hf).2 e he e' he'

/-- **Testing on atlases.** If the sources of a family `e` of charts of the `C¹` maximal atlas of
`M` cover `M` and the sources of a family `e'` of charts of the `C¹` maximal atlas of `N` cover
`N`, a map is in `W^{1,p}_loc(M, N)` exactly when it is continuous and its representative in each
pair of charts `e i`, `e' j` is in the Euclidean class `W^{1,p}_loc`. -/
theorem isSobolevMap_iff_of_iUnion_source_eq_univ {ι κ : Sort*}
    {e : ι → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M)
    (hcover : ⋃ i, (e i).source = univ)
    {e' : κ → OpenPartialHomeomorph N H'} (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas J 1 N)
    (hcover' : ⋃ j, (e' j).source = univ) :
    IsSobolevMap I J p f ↔ Continuous f ∧ ∀ i j,
      MemW1pLoc p ⟨interior (((e i).extend I).target ∩
          ((e i).extend I).symm ⁻¹' (f ⁻¹' (e' j).source)), isOpen_interior⟩
        ((e' j).extend J ∘ f ∘ ((e i).extend I).symm) := by
  refine isSobolevMap_iff_forall_mem_maximalAtlas.trans <| and_congr_right fun hc ↦
    ⟨fun h i j ↦ h _ (he i) _ (he' j), fun h e₂ he₂ e₂' he₂' ↦ ?_⟩
  -- The chart `e₂` gives a point of `M`, and a pair of charts around it supplies completeness.
  obtain ⟨i₀, -⟩ := iUnion_eq_univ_iff.1 hcover (e₂.symm (I.symm 0))
  obtain ⟨j₀, -⟩ := iUnion_eq_univ_iff.1 hcover' (f (e₂.symm (I.symm 0)))
  have := (h i₀ j₀).completeSpace
  refine memW1pLoc_extend_comp_extend_symm_of_forall_exists hc he₂ he₂' fun x _ ↦ ?_
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hcover x
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.1 hcover' (f x)
  exact ⟨e i, he i, e' j, he' j, hi, hj, h i j⟩

end TauCeti
