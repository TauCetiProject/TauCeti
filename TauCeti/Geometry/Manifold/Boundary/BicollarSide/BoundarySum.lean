/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BicollarSide
public import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear

/-!
# The boundary of a side of a bicollared hypersurface

Let `M` be an `(n + 1)`-manifold with boundary, `f : N → M` an `n`-manifold with a bicollar, and
`C` a side of the bicollar, with the atlas `TauCeti.IsBicollar.sideChartedSpaceOfCharts` in which
the charts off the image of `f` are the preferred charts of `M`. If `C` contains the boundary of
`M`, then the boundary of `C` is the disjoint union of the boundary of `M` and `N`. The image of `f`
does not meet the boundary of `M`, by invariance of domain.

Removing an open ball from a manifold with boundary is the basic example
(`Topology.IsOpenEmbedding.boundaryBallExteriorDiffeomorphSum`).

## Main definitions and results

* `TauCeti.IsBicollar.boundarySideDiffeomorphSum`: the diffeomorphism from the boundary of `C` to
  the sum of the boundary of `M` and `N`, of every regularity.
* `TauCeti.IsBicollar.coe_boundarySideDiffeomorphSum_symm_apply_inl` and
  `TauCeti.IsBicollar.coe_boundarySideDiffeomorphSum_symm_apply_inr`: its inverse is the inclusion
  on the boundary of `M` and `f` on `N`.

## Implementation notes

No smoothness of `M`, `N` or the bicollar is assumed: in the preferred charts on both sides the
diffeomorphism is the identity.
-/

public section

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace TauCeti.IsBicollar

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {f : N → M} {b : N × ℝ → M} {C : Set M}

/-- The atlas of a side whose charts off the image of `f` are the preferred charts of `M`. -/
private abbrev sideAtlas (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) : ChartedSpace (EuclideanHalfSpace (n + 1)) C :=
  hb.sideChartedSpaceOfCharts hC hCo (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : M))
    (fun _ _ ↦ mem_chart_source _ _)

private theorem boundary_sideAtlas (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) :
    letI := sideAtlas (n := n) hb hC hCo
    (𝓡∂ (n + 1)).boundary C = Subtype.val ⁻¹' (range f ∪ (𝓡∂ (n + 1)).boundary M) :=
  hb.boundary_sideChartedSpaceOfCharts hC hCo _ _ fun x _ ↦
    (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
      (e := chartAt (EuclideanHalfSpace (n + 1)) (x : M)) (mem_chart_source _ _)).symm

omit [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
private theorem apply_mem_side (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N) :
    f y ∈ C := by
  rw [← collarPiece_apply_zero hb hC y]
  exact (collarPiece hC (y, 0)).property

/-- A bicollared hypersurface does not meet the boundary, by invariance of domain. -/
private theorem disjoint_range_boundary (hb : IsBicollar f b) :
    Disjoint (range f) ((𝓡∂ (n + 1)).boundary M) := by
  refine ModelWithCorners.disjoint_interior_boundary.mono_left ?_
  rintro _ ⟨y, rfl⟩
  rw [← hb.apply_zero y]
  exact hb.isOpenEmbedding.continuous.continuousOn.isInteriorPoint_of_injOn
    (I := (𝓡 n).prod 𝓘(ℝ)) (I' := 𝓡∂ (n + 1)) (by simp) Filter.univ_mem
    hb.isOpenEmbedding.injective.injOn BoundarylessManifold.isInteriorPoint

private def boundaryPoint (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (x : (𝓡∂ (n + 1)).boundary M) :
    letI := sideAtlas (n := n) hb hC hCo
    (𝓡∂ (n + 1)).boundary C :=
  letI := sideAtlas (n := n) hb hC hCo
  ⟨⟨x, hMC x.property⟩, by
    rw [boundary_sideAtlas hb hC hCo]
    exact mem_union_right _ x.property⟩

private def rangePoint (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) (y : N) :
    letI := sideAtlas (n := n) hb hC hCo
    (𝓡∂ (n + 1)).boundary C :=
  letI := sideAtlas (n := n) hb hC hCo
  ⟨⟨f y, apply_mem_side hb hC y⟩, by
    rw [boundary_sideAtlas hb hC hCo]
    exact mem_union_left _ ⟨y, rfl⟩⟩

private theorem mem_boundary_of_notMem_range (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (q : letI := sideAtlas (n := n) hb hC hCo; (𝓡∂ (n + 1)).boundary C)
    (hq : (q.val.val : M) ∉ range f) : (q.val.val : M) ∈ (𝓡∂ (n + 1)).boundary M := by
  let := sideAtlas (n := n) hb hC hCo
  have h : q.val ∈ Subtype.val ⁻¹' (range f ∪ (𝓡∂ (n + 1)).boundary M) := by
    rw [← boundary_sideAtlas hb hC hCo]
    exact q.property
  exact h.resolve_left hq

private def boundarySumHomeomorph (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C) :
    letI := sideAtlas (n := n) hb hC hCo
    (𝓡∂ (n + 1)).boundary C ≃ₜ ((𝓡∂ (n + 1)).boundary M ⊕ N) := by
  let := sideAtlas (n := n) hb hC hCo
  have hg : IsEmbedding fun q : (𝓡∂ (n + 1)).boundary C ↦ q.val.val :=
    IsEmbedding.subtypeVal.comp .subtypeVal
  have hd := disjoint_range_boundary (n := n) hb
  -- The first part is closed since the boundary of `M` is, the second since `C \ range f` is open.
  have hra : range (boundaryPoint hb hC hCo hMC) =
      (fun q : (𝓡∂ (n + 1)).boundary C ↦ q.val.val) ⁻¹' (𝓡∂ (n + 1)).boundary M :=
    Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact x.property) fun q hq ↦ ⟨⟨q.val.val, hq⟩, rfl⟩
  have hrr : range (rangePoint (n := n) hb hC hCo) =
      ((fun q : (𝓡∂ (n + 1)).boundary C ↦ q.val.val) ⁻¹' (C \ range f))ᶜ := by
    ext q
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨y, rfl⟩ h
      exact h.2 ⟨y, rfl⟩
    · obtain ⟨y, hy⟩ := not_not.1 fun h ↦ hq ⟨q.val.property, h⟩
      exact ⟨y, Subtype.ext (Subtype.ext hy)⟩
  have hia : IsClosedEmbedding (boundaryPoint hb hC hCo hMC) :=
    ⟨(IsEmbedding.of_comp_iff hg).1 .subtypeVal, by
      rw [hra]
      exact ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).preimage hg.continuous⟩
  have hir : IsClosedEmbedding (rangePoint (n := n) hb hC hCo) :=
    ⟨(IsEmbedding.of_comp_iff hg).1 hb.isEmbedding, by
      rw [hrr]
      exact (hCo.preimage hg.continuous).isClosed_compl⟩
  have hinj : Function.Injective
      (Sum.elim (boundaryPoint hb hC hCo hMC) (rangePoint (n := n) hb hC hCo)) := by
    rw [Sum.elim_injective]
    refine ⟨hia.injective, hir.injective, fun x y h ↦ ?_⟩
    exact hd.notMem_of_mem_right x.property ⟨y, (congrArg (fun q ↦ q.val.val) h).symm⟩
  have hsurj : Function.Surjective
      (Sum.elim (boundaryPoint hb hC hCo hMC) (rangePoint (n := n) hb hC hCo)) := by
    intro q
    by_cases hq : (q.val.val : M) ∈ range f
    · obtain ⟨y, hy⟩ := hq
      exact ⟨.inr y, Subtype.ext (Subtype.ext hy)⟩
    · exact ⟨.inl ⟨q.val.val, mem_boundary_of_notMem_range hb hC hCo q hq⟩, rfl⟩
  exact ((hia.sumElim hir hinj).isEmbedding.toHomeomorphOfSurjective hsurj).symm

private theorem boundarySumHomeomorph_apply_of_eq (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (q : letI := sideAtlas (n := n) hb hC hCo; (𝓡∂ (n + 1)).boundary C) (y : N)
    (hq : (q.val.val : M) = f y) :
    boundarySumHomeomorph hb hC hCo hMC q = .inr y := by
  let := sideAtlas (n := n) hb hC hCo
  -- By construction the inverse homeomorphism is `Sum.elim` of the two inclusions.
  exact ((Homeomorph.symm_apply_eq _).1
    (show rangePoint (n := n) hb hC hCo y = q from Subtype.ext (Subtype.ext hq.symm))).symm

private theorem boundarySumHomeomorph_apply_of_mem_boundary (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (q : letI := sideAtlas (n := n) hb hC hCo; (𝓡∂ (n + 1)).boundary C)
    (hq : (q.val.val : M) ∈ (𝓡∂ (n + 1)).boundary M) :
    boundarySumHomeomorph hb hC hCo hMC q = .inl ⟨q.val.val, hq⟩ := by
  let := sideAtlas (n := n) hb hC hCo
  -- By construction the inverse homeomorphism is `Sum.elim` of the two inclusions.
  exact ((Homeomorph.symm_apply_eq _).1
    (show boundaryPoint hb hC hCo hMC ⟨q.val.val, hq⟩ = q from rfl)).symm

/-- In a collar chart, a point `q` of the boundary of the side is a point `f y` of the hypersurface,
and its boundary coordinates are the coordinates of `y`. -/
private theorem exists_boundaryProj_collarChart (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) (y₀ : N)
    (q : letI := sideAtlas (n := n) hb hC hCo; (𝓡∂ (n + 1)).boundary C)
    (hq : q.val ∈ (collarChart (n := n) hC hb y₀).source) :
    ∃ y, (q.val.val : M) = f y ∧
      EuclideanHalfSpace.boundaryProj n (collarChart (n := n) hC hb y₀ q.val) =
        chartAt (EuclideanSpace ℝ (Fin n)) y₀ y := by
  let := sideAtlas (n := n) hb hC hCo
  obtain ⟨⟨y, t⟩, hv, -⟩ := exists_of_mem_collarChart_source hb hC y₀ hq
  have hz := (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hq).1 q.property
  rw [← hv, collarChart_apply_collarPiece, EuclideanHalfSpace.collarDiffeomorph_apply_zero] at hz
  have ht : t = 0 :=
    EuclideanHalfSpace.ext_of_boundaryProj (n := 0) (by ext i; exact Fin.elim0 i) hz
  subst ht
  refine ⟨y, by rw [← hv, collarPiece_apply_zero hb hC], ?_⟩
  rw [← hv, collarChart_apply_collarPiece, EuclideanHalfSpace.boundaryProj_coe,
    EuclideanHalfSpace.euclideanHalfSpaceBoundaryProj_collarDiffeomorph]

/-- In the preferred charts, the homeomorphism from the boundary of the side to the sum is the
identity. -/
private theorem chartAt_boundarySumHomeomorph (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (p q : letI := sideAtlas (n := n) hb hC hCo; (𝓡∂ (n + 1)).boundary C)
    (hq : letI := sideAtlas (n := n) hb hC hCo
      q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    letI := sideAtlas (n := n) hb hC hCo
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hb hC hCo hMC p)
      (boundarySumHomeomorph hb hC hCo hMC q) =
        chartAt (EuclideanSpace ℝ (Fin n)) p q := by
  let := sideAtlas (n := n) hb hC hCo
  rw [boundaryChartedSpace_chartAt_source, mem_preimage] at hq
  rw [boundaryChartedSpace_chartAt_apply]
  by_cases hp : (p.val.val : M) ∈ range f
  · have hpr : chartAt (EuclideanHalfSpace (n + 1)) p.val =
        collarChart (n := n) hC hb hp.choose := by
      rw [sideChartedSpaceOfCharts_chartAt, dite_eq_left hp]
    rw [hpr] at hq ⊢
    obtain ⟨y, hy, hyq⟩ := exists_boundaryProj_collarChart hb hC hCo hp.choose q hq
    rw [hyq, boundarySumHomeomorph_apply_of_eq hb hC hCo hMC p _ hp.choose_spec.symm,
      boundarySumHomeomorph_apply_of_eq hb hC hCo hMC q y hy, sum_chartAt_inr_apply]
  · have hpr : chartAt (EuclideanHalfSpace (n + 1)) p.val =
        offRangeChart (n := n) hCo p.val hp
          (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : M)) := by
      rw [sideChartedSpaceOfCharts_chartAt, dite_eq_right hp]
    rw [hpr] at hq ⊢
    have hqr := ((mem_offRangeChart_source_iff hCo p.val hp _).1 hq).1
    rw [offRangeChart_apply hCo p.val hp _ hqr,
      boundarySumHomeomorph_apply_of_mem_boundary hb hC hCo hMC p
        (mem_boundary_of_notMem_range hb hC hCo p hp),
      boundarySumHomeomorph_apply_of_mem_boundary hb hC hCo hMC q
        (mem_boundary_of_notMem_range hb hC hCo q hqr),
      sum_chartAt_inl_apply, boundaryChartedSpace_chartAt_apply]

private theorem eventually_chartAt_boundarySumHomeomorph (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (p : letI := sideAtlas (n := n) hb hC hCo; (𝓡∂ (n + 1)).boundary C) :
    letI := sideAtlas (n := n) hb hC hCo
    ∀ᶠ q in 𝓝 p, chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hb hC hCo hMC p)
      (boundarySumHomeomorph hb hC hCo hMC q) =
        ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))
          (chartAt (EuclideanSpace ℝ (Fin n)) p q) := by
  let := sideAtlas (n := n) hb hC hCo
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) p).open_source.mem_nhds
    (mem_chart_source _ p)] with q hq
  exact chartAt_boundarySumHomeomorph hb hC hCo hMC p q hq

/-- Let `M` be a manifold with boundary and `C` a side of a bicollar of `f : N → M` that contains
the boundary of `M`. This is the diffeomorphism from the boundary of `C`, for the atlas
`sideChartedSpaceOfCharts` with the preferred charts of `M` off the image of `f`, to the sum of the
boundary of `M` and `N`. Its inverse is the inclusion on the boundary of `M` and `f` on `N`. -/
def boundarySideDiffeomorphSum (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C) (k : WithTop ℕ∞) :
    letI := hb.sideChartedSpaceOfCharts hC hCo
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : M)) (fun _ _ ↦ mem_chart_source _ _)
    (𝓡∂ (n + 1)).boundary C ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ (↥((𝓡∂ (n + 1)).boundary M) ⊕ N) := by
  let := sideAtlas (n := n) hb hC hCo
  exact (boundarySumHomeomorph hb hC hCo hMC).toDiffeomorphOfChartAt
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
    (eventually_chartAt_boundarySumHomeomorph hb hC hCo hMC) k

/-- The inverse of `boundarySideDiffeomorphSum` is the inclusion on the boundary of `M`. -/
@[simp]
theorem coe_boundarySideDiffeomorphSum_symm_apply_inl (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (k : WithTop ℕ∞) (x : (𝓡∂ (n + 1)).boundary M) :
    letI := hb.sideChartedSpaceOfCharts hC hCo
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : M)) (fun _ _ ↦ mem_chart_source _ _)
    ((hb.boundarySideDiffeomorphSum hC hCo hMC k).symm (.inl x)).val.val = x.val := by
  rw [← Diffeomorph.coe_toHomeomorph_symm, boundarySideDiffeomorphSum,
    Homeomorph.toHomeomorph_toDiffeomorphOfChartAt]
  -- By construction the inverse homeomorphism is `Sum.elim` of the two inclusions.
  rfl

/-- The inverse of `boundarySideDiffeomorphSum` is `f` on `N`. -/
@[simp]
theorem coe_boundarySideDiffeomorphSum_symm_apply_inr (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (k : WithTop ℕ∞) (y : N) :
    letI := hb.sideChartedSpaceOfCharts hC hCo
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : M)) (fun _ _ ↦ mem_chart_source _ _)
    ((hb.boundarySideDiffeomorphSum hC hCo hMC k).symm (.inr y)).val.val = f y := by
  rw [← Diffeomorph.coe_toHomeomorph_symm, boundarySideDiffeomorphSum,
    Homeomorph.toHomeomorph_toDiffeomorphOfChartAt]
  -- By construction the inverse homeomorphism is `Sum.elim` of the two inclusions.
  rfl

/-- A point `q` of the boundary of the side that is `f y` is sent to `.inr y` by
`boundarySideDiffeomorphSum`. -/
theorem boundarySideDiffeomorphSum_apply_of_eq (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (k : WithTop ℕ∞)
    (q :
      letI := hb.sideChartedSpaceOfCharts hC hCo
        (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : M)) (fun _ _ ↦ mem_chart_source _ _)
      (𝓡∂ (n + 1)).boundary C)
    (y : N) (hq : (q.val.val : M) = f y) :
    hb.boundarySideDiffeomorphSum hC hCo hMC k q = .inr y := by
  rw [boundarySideDiffeomorphSum, Homeomorph.coe_toDiffeomorphOfChartAt]
  exact boundarySumHomeomorph_apply_of_eq hb hC hCo hMC q y hq

/-- A point `q` of the boundary of the side that lies in the boundary of `M` is sent to
`.inl ⟨q, hq⟩` by `boundarySideDiffeomorphSum`. -/
theorem boundarySideDiffeomorphSum_apply_of_mem_boundary (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (hMC : (𝓡∂ (n + 1)).boundary M ⊆ C)
    (k : WithTop ℕ∞)
    (q :
      letI := hb.sideChartedSpaceOfCharts hC hCo
        (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : M)) (fun _ _ ↦ mem_chart_source _ _)
      (𝓡∂ (n + 1)).boundary C)
    (hq : (q.val.val : M) ∈ (𝓡∂ (n + 1)).boundary M) :
    hb.boundarySideDiffeomorphSum hC hCo hMC k q = .inl ⟨q.val.val, hq⟩ := by
  rw [boundarySideDiffeomorphSum, Homeomorph.coe_toDiffeomorphOfChartAt]
  exact boundarySumHomeomorph_apply_of_mem_boundary hb hC hCo hMC q hq

end TauCeti.IsBicollar
