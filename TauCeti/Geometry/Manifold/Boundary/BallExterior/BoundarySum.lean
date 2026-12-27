/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# The boundary of a ball exterior in a manifold with boundary

If the image of a coordinate ball lies in the interior of a manifold with boundary, its exterior
has a natural atlas consisting of the original ambient charts away from the coordinate sphere and
collar charts on that sphere. Its intrinsic boundary is the disjoint union of the original
ambient boundary and the coordinate sphere.

## References

* `TauCeti/Geometry/Manifold/Boundary/BallExterior.lean`, especially the polar-coordinate
  construction `TauCeti.isLocalDiffeomorph_sphereBicollar`, used here with the half-space target
  model, and the openness of the exterior away from the sphere.
* `TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean`: the atlas and the proofs that its
  transition maps are smooth use `TauCeti.IsBicollar.offCollarChartedSpace` with ambient
  half-space charts.
-/

public section

noncomputable section

open Set Metric Topology Filter
open TauCeti
open scoped Manifold ContDiff
open OpenPartialHomeomorph (mem_target_and_mem_source_of_mem_symm_trans_source)

namespace Topology.IsOpenEmbedding

variable {E X : Type*} {n : ℕ} [NormedAddCommGroup E] [TopologicalSpace X]
  [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {φ : E → X} {r : ℝ}

private abbrev C (φ : E → X) (r : ℝ) := TauCeti.ballExterior φ r

private abbrev S (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private abbrev f (φ : E → X) (r : ℝ) : S E → X := fun u ↦ φ (r • (u : E))

omit [T2Space X] in
private theorem preimage_bicollar (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    TauCeti.sphereBicollar φ r ⁻¹' C φ r = univ ×ˢ Ici 0 :=
  TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr

/-- The exterior atlas assembled from collar charts and ambient half-space charts off
the coordinate sphere. -/
@[instance_reducible]
def ballExteriorChartedSpaceOfHalfSpace (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (TauCeti.ballExterior φ r) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact IsBicollar.offCollarChartedSpace (hφ.isBicollar_sphereBicollar hr)
    (preimage_bicollar hφ hr) (hφ.isOpen_ballExterior_sdiff_range hr)
    (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (fun _ _ ↦ mem_chart_source _ _)

open Classical in
private theorem ballExteriorChartedSpaceOfHalfSpace_chartAt (hφ : IsOpenEmbedding φ)
    (hr : 0 < r) (x : C φ r) :
    letI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    chartAt (EuclideanHalfSpace (n + 1)) x =
      if h : (x : X) ∈ range (f φ r) then
        IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
          (hφ.isBicollar_sphereBicollar hr) h.choose
      else IsBicollar.offCollarChart (n := n) (hφ.isOpen_ballExterior_sdiff_range hr) x h
        (chartAt (EuclideanHalfSpace (n + 1)) (x : X)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
  apply IsBicollar.offCollarChartedSpace_chartAt

/-- The exterior atlas is `C^k` when the coordinate embedding is a `C^k` local diffeomorphism
and `k ≤ ∞`. -/
theorem isManifold_ballExteriorChartedSpaceOfHalfSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    IsManifold (𝓡∂ (n + 1)) k (TauCeti.ballExterior φ r) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : IsManifold (𝓡 n) k (S E) := IsManifold.of_le le_top
  have hbd := TauCeti.isLocalDiffeomorph_sphereBicollar (n := n) hφd hk hr.ne'
  simpa only [ballExteriorChartedSpaceOfHalfSpace] using
    (IsBicollar.isManifold_offCollarChartedSpace (hφ.isBicollar_sphereBicollar hr) hbd
      (preimage_bicollar hφ hr) (hφ.isOpen_ballExterior_sdiff_range hr)
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (fun _ _ ↦ mem_chart_source _ _)
      (fun _ _ ↦ contMDiffOn_chart) (fun _ _ ↦ contMDiffOn_chart_symm))

/-- The inclusion of the exterior into `X` is `C^k` for
`ballExteriorChartedSpaceOfHalfSpace`. -/
theorem contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (Subtype.val : TauCeti.ballExterior φ r → X) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : IsManifold (𝓡 n) k (S E) := IsManifold.of_le le_top
  have hbd := (TauCeti.isLocalDiffeomorph_sphereBicollar (n := n) hφd hk hr.ne').contMDiff
  simpa only [ballExteriorChartedSpaceOfHalfSpace] using
    (IsBicollar.contMDiff_subtypeVal_offCollarChartedSpace (hφ.isBicollar_sphereBicollar hr) hbd
      (preimage_bicollar hφ hr) (hφ.isOpen_ballExterior_sdiff_range hr)
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (fun _ _ ↦ mem_chart_source _ _)
      (fun _ _ ↦ contMDiffOn_chart_symm))

/-- The intrinsic boundary of the exterior atlas is the union of the coordinate sphere and the
ambient boundary. -/
theorem boundary_ballExteriorChartedSpaceOfHalfSpace (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r) =
      Subtype.val ⁻¹' (range (fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) ∪
        (𝓡∂ (n + 1)).boundary X) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  simpa only [ballExteriorChartedSpaceOfHalfSpace, f] using
    (IsBicollar.boundary_offCollarChartedSpace (D := (𝓡∂ (n + 1)).boundary X)
      (hφ.isBicollar_sphereBicollar hr) (preimage_bicollar hφ hr)
      (hφ.isOpen_ballExterior_sdiff_range hr)
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (fun _ _ ↦ mem_chart_source _ _)
      (fun x _ ↦ (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
        (e := chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (mem_chart_source _ _)).symm))

/-- The intrinsic interior of the exterior atlas is the complement of the coordinate sphere and
the ambient boundary. -/
theorem interior_ballExteriorChartedSpaceOfHalfSpace (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    (𝓡∂ (n + 1)).interior (TauCeti.ballExterior φ r) =
      Subtype.val ⁻¹' (range (fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) ∪
        (𝓡∂ (n + 1)).boundary X)ᶜ := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  simpa only [ballExteriorChartedSpaceOfHalfSpace, f] using
    (IsBicollar.interior_offCollarChartedSpace (D := (𝓡∂ (n + 1)).boundary X)
      (hφ.isBicollar_sphereBicollar hr) (preimage_bicollar hφ hr)
      (hφ.isOpen_ballExterior_sdiff_range hr)
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (fun _ _ ↦ mem_chart_source _ _)
      (fun x _ ↦ (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
        (e := chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (mem_chart_source _ _)).symm))

section BoundarySum

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem notMem_boundary_of_mem_range (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    {x : X} (hx : x ∈ range φ) : x ∉ (𝓡∂ (n + 1)).boundary X := by
  have hi := hφi hx
  rw [← ModelWithCorners.compl_boundary] at hi
  exact hi

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem mem_exterior_of_mem_boundary (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    {x : X} (hx : x ∈ (𝓡∂ (n + 1)).boundary X) : x ∈ C φ r := by
  rw [TauCeti.mem_ballExterior]
  rintro ⟨y, -, rfl⟩
  exact notMem_boundary_of_mem_range hφi ⟨y, rfl⟩ hx

omit [T2Space X] in
private theorem mem_exterior_range (hφ : IsOpenEmbedding φ) (hr : 0 < r) (u : S E) :
    f φ r u ∈ C φ r := by
  have h := (IsBicollar.collarPiece (preimage_bicollar hφ hr) (u, 0)).property
  rwa [IsBicollar.collarPiece_apply_zero (hφ.isBicollar_sphereBicollar hr)
    (preimage_bicollar hφ hr)] at h

omit [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem notMem_range_of_mem_boundary (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    {x : X} (hx : x ∈ (𝓡∂ (n + 1)).boundary X) : x ∉ range (f φ r) := by
  rintro ⟨u, rfl⟩
  exact notMem_boundary_of_mem_range hφi ⟨r • (u : E), rfl⟩ hx

private theorem mem_boundary_boundaryPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (x : (𝓡∂ (n + 1)).boundary X) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    (⟨x.val, mem_exterior_of_mem_boundary hφi x.property⟩ : C φ r) ∈
      (𝓡∂ (n + 1)).boundary (C φ r) := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  rw [boundary_ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr]
  exact mem_union_right _ x.property

private theorem mem_boundary_rangePoint (hφ : IsOpenEmbedding φ) (hr : 0 < r) (u : S E) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    (⟨f φ r u, mem_exterior_range hφ hr u⟩ : C φ r) ∈
      (𝓡∂ (n + 1)).boundary (C φ r) := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  rw [boundary_ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr]
  exact mem_union_left _ ⟨u, rfl⟩

private def boundaryPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (x : (𝓡∂ (n + 1)).boundary X) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    (𝓡∂ (n + 1)).boundary (C φ r) :=
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  ⟨⟨x.val, mem_exterior_of_mem_boundary hφi x.property⟩,
    mem_boundary_boundaryPoint (n := n) hφ hr hφi x⟩

private def rangePoint (hφ : IsOpenEmbedding φ) (hr : 0 < r) (u : S E) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    (𝓡∂ (n + 1)).boundary (C φ r) :=
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  ⟨⟨f φ r u, mem_exterior_range hφ hr u⟩, mem_boundary_rangePoint (n := n) hφ hr u⟩

private theorem boundary_of_notMem_range (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r))
    (hq : (q.val.val : X) ∉ range (f φ r)) :
    (q.val.val : X) ∈ (𝓡∂ (n + 1)).boundary X := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  have hb : q.val ∈ Subtype.val ⁻¹' (range (f φ r) ∪ (𝓡∂ (n + 1)).boundary X) := by
    rw [← boundary_ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr]
    exact q.property
  exact hb.resolve_left hq

open Classical in
private def boundarySplit (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r)) :
    (𝓡∂ (n + 1)).boundary X ⊕ S E :=
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  if h : (q.val.val : X) ∈ range (f φ r) then .inr h.choose
    else .inl ⟨q.val.val, boundary_of_notMem_range hφ hr q h⟩

omit [T2Space X] in
private theorem injective_range (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    Function.Injective (f φ r) := fun _ _ h ↦
  Subtype.ext (smul_right_injective E hr.ne' (hφ.injective h))

private theorem boundarySplit_boundaryPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (x : (𝓡∂ (n + 1)).boundary X) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    boundarySplit hφ hr (boundaryPoint (n := n) hφ hr hφi x) = .inl x := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  have h : (boundaryPoint (n := n) hφ hr hφi x).val.val ∉ range (f φ r) :=
    notMem_range_of_mem_boundary hφi x.property
  rw [boundarySplit, dite_eq_right h]
  rfl

private theorem boundarySplit_rangePoint (hφ : IsOpenEmbedding φ) (hr : 0 < r) (u : S E) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    boundarySplit hφ hr (rangePoint (n := n) hφ hr u) =
      (Sum.inr u : (𝓡∂ (n + 1)).boundary X ⊕ S E) := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  have h : (rangePoint (n := n) hφ hr u).val.val ∈ range (f φ r) := ⟨u, rfl⟩
  rw [boundarySplit, dite_eq_left h]
  congr 1
  exact injective_range hφ hr h.choose_spec

private def boundaryEquiv (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    ((𝓡∂ (n + 1)).boundary X ⊕ S E) ≃ (𝓡∂ (n + 1)).boundary (C φ r) :=
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  { toFun := Sum.elim (boundaryPoint (n := n) hφ hr hφi) (rangePoint (n := n) hφ hr)
    invFun := boundarySplit hφ hr
    left_inv x := by
      obtain x | x := x
      · exact boundarySplit_boundaryPoint (n := n) hφ hr hφi x
      · exact boundarySplit_rangePoint (n := n) hφ hr x
    right_inv q := by
      by_cases h : (q.val.val : X) ∈ range (f φ r)
      · rw [boundarySplit, dite_eq_left h]
        exact Subtype.ext (Subtype.ext h.choose_spec)
      · rw [boundarySplit, dite_eq_right h]
        exact Subtype.ext (Subtype.ext rfl) }

private def boundarySumHomeomorph (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    (𝓡∂ (n + 1)).boundary (C φ r) ≃ₜ ((𝓡∂ (n + 1)).boundary X ⊕ S E) := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hg : IsClosedEmbedding fun q : (𝓡∂ (n + 1)).boundary (C φ r) ↦ q.val.val :=
    hφ.isClosed_ballExterior.isClosedEmbedding_subtypeVal.comp
      ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional
        (C φ r)).isClosedEmbedding_subtypeVal
  have hia : IsClosedEmbedding (boundaryPoint (n := n) hφ hr hφi) :=
    (IsClosedEmbedding.of_comp_iff hg).1
      ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional X).isClosedEmbedding_subtypeVal
  have hfc : Continuous (f φ r) := hφ.continuous.comp (by fun_prop)
  have hfe : IsClosedEmbedding (f φ r) := hfc.isClosedEmbedding (injective_range hφ hr)
  have hir : IsClosedEmbedding (rangePoint (n := n) hφ hr) :=
    (IsClosedEmbedding.of_comp_iff hg).1 hfe
  exact (Equiv.toHomeomorphOfContinuousClosed (boundaryEquiv hφ hr hφi)
    (hia.continuous.sumElim hir.continuous) (hia.isClosedMap.sumElim hir.isClosedMap)).symm

@[simp] private theorem boundarySumHomeomorph_apply (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (q : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r)) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    boundarySumHomeomorph hφ hr hφi q = boundarySplit hφ hr q := rfl

@[simp] private theorem boundarySumHomeomorph_symm_apply_inl (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (x : (𝓡∂ (n + 1)).boundary X) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    (boundarySumHomeomorph hφ hr hφi).symm (.inl x) = boundaryPoint (n := n) hφ hr hφi x := rfl

@[simp] private theorem boundarySumHomeomorph_symm_apply_inr (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (u : S E) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    (boundarySumHomeomorph hφ hr hφi).symm (.inr u) = rangePoint (n := n) hφ hr u := rfl

end BoundarySum

section Charts

private theorem boundarySplit_of_mem_range (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r))
    (h : (q.val.val : X) ∈ range (f φ r)) : boundarySplit hφ hr q = .inr h.choose := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  rw [boundarySplit, dite_eq_left h]

private theorem boundarySplit_of_notMem_range (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r))
    (h : (q.val.val : X) ∉ range (f φ r)) :
    boundarySplit hφ hr q = .inl ⟨q.val.val, boundary_of_notMem_range hφ hr q h⟩ := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  rw [boundarySplit, dite_eq_right h]

private theorem range_normal_eq_zero (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r))
    (u : S E) (v : S E × EuclideanHalfSpace 1)
    (hv : IsBicollar.collarPiece (preimage_bicollar hφ hr) v = q.val)
    (hu : q.val ∈ (IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).source) : v.2 = 0 := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  have hz := (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
    (e := IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u) (x := q.val) hu).1 q.property
  rw [← hv, IsBicollar.collarChart_apply_collarPiece,
    EuclideanHalfSpace.collarDiffeomorph_apply_zero] at hz
  apply EuclideanHalfSpace.ext_of_boundaryProj (n := 0) _ hz
  ext i
  exact Fin.elim0 i

private theorem chartAt_homeomorph_of_mem_range (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (p q : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r))
    (hp : (p.val.val : X) ∈ range (f φ r))
    (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
      (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  rw [TauCeti.boundaryChartedSpace_chartAt_source, mem_preimage] at hq
  have hpr : chartAt (EuclideanHalfSpace (n + 1)) p.val =
      IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
    (hφ.isBicollar_sphereBicollar hr) hp.choose := by
    rw [ballExteriorChartedSpaceOfHalfSpace_chartAt, dite_eq_left hp]
  rw [hpr] at hq
  obtain ⟨v, hv, -⟩ := IsBicollar.exists_of_mem_collarChart_source (n := n)
    (hφ.isBicollar_sphereBicollar hr) (preimage_bicollar hφ hr) hp.choose hq
  have hv0 := range_normal_eq_zero hφ hr q hp.choose v hv hq
  have hqv : f φ r v.1 = q.val.val := by
    rw [← hv, show v = (v.1, 0) from Prod.ext rfl hv0,
      IsBicollar.collarPiece_apply_zero (hφ.isBicollar_sphereBicollar hr)
        (preimage_bicollar hφ hr)]
  have hqr : (q.val.val : X) ∈ range (f φ r) := ⟨v.1, hqv⟩
  have hformula : IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
    (hφ.isBicollar_sphereBicollar hr) hp.choose q.val =
      EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
        (chartAt (EuclideanSpace ℝ (Fin n)) hp.choose v.1, v.2) := by
    rw [← hv, IsBicollar.collarChart_apply_collarPiece]
  have hvc : v.1 = hqr.choose := injective_range hφ hr (hqv.trans hqr.choose_spec.symm)
  have hpmap : boundarySumHomeomorph hφ hr hφi p = .inr hp.choose := by
    rw [boundarySumHomeomorph_apply, boundarySplit_of_mem_range hφ hr p hp]
  have hqmap : boundarySumHomeomorph hφ hr hφi q = .inr hqr.choose := by
    rw [boundarySumHomeomorph_apply, boundarySplit_of_mem_range hφ hr q hqr]
  calc
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
        (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n))
          hp.choose hqr.choose := by rw [hpmap, hqmap, sum_chartAt_inr_apply]
    _ = chartAt (EuclideanSpace ℝ (Fin n)) hp.choose v.1 := by rw [hvc]
    _ = EuclideanHalfSpace.boundaryProj n (IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
    (hφ.isBicollar_sphereBicollar hr) hp.choose q.val) := by
      rw [hformula, EuclideanHalfSpace.boundaryProj_coe,
        TauCeti.EuclideanHalfSpace.boundaryProj_collarDiffeomorph]
    _ = EuclideanHalfSpace.boundaryProj n (chartAt (EuclideanHalfSpace (n + 1)) p.val q.val) := by
      rw [hpr]
    _ = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
      rw [TauCeti.boundaryChartedSpace_chartAt_apply]

private theorem chartAt_homeomorph_of_notMem_range (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (p q : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r))
    (hp : (p.val.val : X) ∉ range (f φ r))
    (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
      (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  rw [TauCeti.boundaryChartedSpace_chartAt_source, mem_preimage] at hq
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hpr : chartAt (EuclideanHalfSpace (n + 1)) p.val =
      IsBicollar.offCollarChart (n := n) (hφ.isOpen_ballExterior_sdiff_range hr) p.val hp
        (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : X)) := by
    rw [ballExteriorChartedSpaceOfHalfSpace_chartAt, dite_eq_right hp]
  rw [hpr] at hq
  have hqr := ((IsBicollar.mem_offCollarChart_source_iff
    (hφ.isOpen_ballExterior_sdiff_range hr) p.val hp
      (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : X))).1 hq).1
  have hpmap : boundarySumHomeomorph hφ hr hφi p =
      .inl ⟨p.val.val, boundary_of_notMem_range hφ hr p hp⟩ := by
    rw [boundarySumHomeomorph_apply, boundarySplit_of_notMem_range hφ hr p hp]
  have hqmap : boundarySumHomeomorph hφ hr hφi q =
      .inl ⟨q.val.val, boundary_of_notMem_range hφ hr q hqr⟩ := by
    rw [boundarySumHomeomorph_apply, boundarySplit_of_notMem_range hφ hr q hqr]
  calc
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
        (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n))
          (⟨p.val.val, boundary_of_notMem_range hφ hr p hp⟩ : (𝓡∂ (n + 1)).boundary X)
          ⟨q.val.val, boundary_of_notMem_range hφ hr q hqr⟩ := by
      rw [hpmap, hqmap, sum_chartAt_inl_apply]
    _ = EuclideanHalfSpace.boundaryProj n
        (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : X) (q.val.val : X)) := by
      rw [TauCeti.boundaryChartedSpace_chartAt_apply]
    _ = EuclideanHalfSpace.boundaryProj n (IsBicollar.offCollarChart (n := n)
        (hφ.isOpen_ballExterior_sdiff_range hr) p.val hp
        (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : X)) q.val) := by
      rw [IsBicollar.offCollarChart_apply (hφ.isOpen_ballExterior_sdiff_range hr) p.val hp
        (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : X)) hqr]
    _ = EuclideanHalfSpace.boundaryProj n (chartAt (EuclideanHalfSpace (n + 1)) p.val q.val) := by
      rw [hpr]
    _ = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
      rw [TauCeti.boundaryChartedSpace_chartAt_apply]

private theorem eventually_chartAt_homeomorph (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (p : letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
      (𝓡∂ (n + 1)).boundary (C φ r)) :
    ∀ᶠ q in 𝓝 p, chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
      (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) p).open_source.mem_nhds
    (mem_chart_source _ p)] with q hq
  by_cases hp : (p.val.val : X) ∈ range (f φ r)
  · exact chartAt_homeomorph_of_mem_range hφ hr hφi p q hp hq
  · exact chartAt_homeomorph_of_notMem_range hφ hr hφi p q hp hq

end Charts

omit [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem range_subset_interior {k : WithTop ℕ∞}
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk0 : k ≠ 0) :
    range φ ⊆ (𝓡∂ (n + 1)).interior X := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ φ ⁻¹' (𝓡∂ (n + 1)).interior X := by
    rw [hφd.preimage_interior hk0, ModelWithCorners.interior_eq_univ]
    exact mem_univ _
  exact hx

/-- **The boundary of a coordinate-ball exterior is the ambient boundary plus the round
sphere.** If `φ` is a `C^k` local diffeomorphism with `k ≤ ∞` and `k ≠ 0`, its exterior has the
boundary diffeomorphism below for `ballExteriorChartedSpaceOfHalfSpace`. -/
def boundaryBallExteriorDiffeomorphSum {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hk0 : k ≠ 0) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    haveI := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
    (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      (↥((𝓡∂ (n + 1)).boundary X) ⊕ Metric.sphere (0 : E) 1) := by
  let := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
  have := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
  have _hφi := range_subset_interior hφd hk0
  exact (boundarySumHomeomorph hφ hr _hφi).toDiffeomorphOfChartAt
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
    (fun p ↦ (eventually_chartAt_homeomorph hφ hr _hφi p).mono fun _ hq ↦ by simpa using hq) k

/-- Under the hypotheses of `boundaryBallExteriorDiffeomorphSum`, its inverse on the
ambient-boundary summand is the original point, viewed in the exterior. -/
@[simp]
theorem coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inl {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hk0 : k ≠ 0) (x : (𝓡∂ (n + 1)).boundary X) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    haveI := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
    ((boundaryBallExteriorDiffeomorphSum hφ hφd hk hr hk0).symm (.inl x)).val.val = x.val := by
  let := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
  have := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
  have _hφi := range_subset_interior hφd hk0
  rw [← Diffeomorph.coe_toHomeomorph_symm, boundaryBallExteriorDiffeomorphSum,
    Homeomorph.toHomeomorph_toDiffeomorphOfChartAt, boundarySumHomeomorph_symm_apply_inl]
  rfl

/-- Under the hypotheses of `boundaryBallExteriorDiffeomorphSum`, its inverse on the sphere
summand is the range point `φ (r • u)`. -/
@[simp]
theorem coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inr {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hk0 : k ≠ 0) (u : Metric.sphere (0 : E) 1) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    haveI := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
    ((boundaryBallExteriorDiffeomorphSum hφ hφd hk hr hk0).symm (.inr u)).val.val =
      φ (r • (u : E)) := by
  let := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
  have := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
  have _hφi := range_subset_interior hφd hk0
  rw [← Diffeomorph.coe_toHomeomorph_symm, boundaryBallExteriorDiffeomorphSum,
    Homeomorph.toHomeomorph_toDiffeomorphOfChartAt, boundarySumHomeomorph_symm_apply_inr]
  rfl

/-- If `q` is explicitly `φ (r • u)`, then the forward boundary diffeomorphism returns `.inr u`.
The hypotheses on `φ`, `k`, and `r` are those of `boundaryBallExteriorDiffeomorphSum`. -/
theorem boundaryBallExteriorDiffeomorphSum_apply_of_mem_range {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hk0 : k ≠ 0)
    (q : letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
      haveI := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
      (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r))
    (u : Metric.sphere (0 : E) 1) (hu : (q.val.val : X) = φ (r • (u : E))) :
    boundaryBallExteriorDiffeomorphSum hφ hφd hk hr hk0 q = .inr u := by
  let := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
  have := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
  have _hφi := range_subset_interior hφd hk0
  have hq : (q.val.val : X) ∈ range (f φ r) := ⟨u, hu.symm⟩
  rw [boundaryBallExteriorDiffeomorphSum, Homeomorph.coe_toDiffeomorphOfChartAt,
    boundarySumHomeomorph_apply, boundarySplit_of_mem_range hφ hr q hq]
  congr 1
  exact injective_range hφ hr (hq.choose_spec.trans hu)

/-- On a point `q` of the ambient boundary, the forward boundary diffeomorphism returns
`.inl ⟨_, hx⟩`, with the supplied boundary witness `hx`. The other hypotheses are those of
`boundaryBallExteriorDiffeomorphSum`. -/
theorem boundaryBallExteriorDiffeomorphSum_apply_of_mem_boundary {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hk0 : k ≠ 0)
    (q : letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
      haveI := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
      (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r))
    (hx : (q.val.val : X) ∈ (𝓡∂ (n + 1)).boundary X) :
    boundaryBallExteriorDiffeomorphSum hφ hφd hk hr hk0 q = .inl ⟨q.val.val, hx⟩ := by
  let := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
  have := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr
  have _hφi := range_subset_interior hφd hk0
  have hq : (q.val.val : X) ∉ range (f φ r) := notMem_range_of_mem_boundary _hφi hx
  rw [boundaryBallExteriorDiffeomorphSum, Homeomorph.coe_toDiffeomorphOfChartAt,
    boundarySumHomeomorph_apply]
  exact boundarySplit_of_notMem_range hφ hr q hq

/-- The boundary of the exterior is nonempty: it contains the coordinate sphere. -/
theorem nonempty_boundary (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    Nonempty ((𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r)) := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (R := ℝ) (n := n) Fact.out
  obtain ⟨u, hu⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  exact ⟨rangePoint (n := n) hφ hr ⟨u, hu⟩⟩

omit [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
/-- The ambient boundary and the coordinate sphere are disjoint. -/
theorem disjoint_boundary_range (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) :
    Disjoint ((𝓡∂ (n + 1)).boundary X)
      (range (fun u : Metric.sphere (0 : E) 1 ↦ φ (r • (u : E)))) := by
  rw [Set.disjoint_left]
  exact fun _ hx hxr ↦ notMem_range_of_mem_boundary hφi hx hxr

end Topology.IsOpenEmbedding
