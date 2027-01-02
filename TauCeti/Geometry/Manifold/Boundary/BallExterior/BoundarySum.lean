/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.Boundary.BicollarSide.BoundarySum

/-!
# The boundary of a ball exterior in a manifold with boundary

Removing coordinate balls from manifolds with boundary is the basic cut-and-paste step in the
construction of connected sums. For every open embedding `φ` and every `r > 0`, this file equips
`TauCeti.ballExterior φ r` with an atlas consisting of ambient charts away from the coordinate
sphere and collar charts on that sphere. Its boundary is the disjoint union of the coordinate sphere
and the ambient boundary.

## Main definitions and results

* `Topology.IsOpenEmbedding.boundaryBallExteriorDiffeomorphSum`: the diffeomorphism, of every
  regularity, from the boundary of the exterior to the sum of the ambient boundary and the round
  sphere. It is a case of `TauCeti.IsBicollar.boundarySideDiffeomorphSum`.
* `Topology.IsOpenEmbedding.coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inl` and
  `Topology.IsOpenEmbedding.coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inr`: its inverse is
  the inclusion on the ambient boundary and `u ↦ φ (r • u)` on the sphere.
* `Topology.IsOpenEmbedding.ballExteriorChartedSpaceOfHalfSpace`: the exterior atlas.
* `Topology.IsOpenEmbedding.ballExteriorChartedSpaceOfHalfSpace_chartAt`: its preferred chart is a
  collar chart on the coordinate sphere and an ambient chart away from it.
* `Topology.IsOpenEmbedding.isManifold_ballExteriorChartedSpaceOfHalfSpace`: if `X` is a `C^k`
  manifold with boundary, `k ≤ ∞`, and the open embedding `φ` is a `C^k` local diffeomorphism,
  the exterior is a `C^k` manifold with boundary.
* `Topology.IsOpenEmbedding.contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace`: if `X` is a
  `C^k` manifold with boundary and the open embedding `φ` is `C^k`, the inclusion of the exterior
  into `X` is `C^k`.
* `Topology.IsOpenEmbedding.boundary_ballExteriorChartedSpaceOfHalfSpace` and
  `Topology.IsOpenEmbedding.interior_ballExteriorChartedSpaceOfHalfSpace`: the boundary and interior
  of the exterior atlas.
* `Topology.IsOpenEmbedding.nonempty_boundary_ballExteriorChartedSpaceOfHalfSpace`: the coordinate
  sphere makes the boundary nonempty.

## References

* `TauCeti/Geometry/Manifold/Boundary/BallExterior.lean`: the case without boundary and the
  sphere-bicollar construction used here.
* `TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean`: the general atlas on a side of a
  bicollared hypersurface.
* `TauCeti/Geometry/Manifold/Boundary/BicollarSide/BoundarySum.lean`: the boundary of such a side.
-/

public section

noncomputable section

open Set Metric Topology Filter
open TauCeti
open scoped Manifold ContDiff

namespace Topology.IsOpenEmbedding

variable {E X : Type*} {n : ℕ} [NormedAddCommGroup E] [TopologicalSpace X]
  [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {φ : E → X} {r : ℝ}

private abbrev S (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private abbrev f (φ : E → X) (r : ℝ) : S E → X := fun u ↦ φ (r • (u : E))

/-- The exterior atlas assembled from collar charts and ambient half-space charts off
the coordinate sphere. -/
@[instance_reducible]
def ballExteriorChartedSpaceOfHalfSpace (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (TauCeti.ballExterior φ r) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact IsBicollar.sideChartedSpaceOfCharts (hφ.isBicollar_sphereBicollar hr)
    (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
    (hφ.isOpen_ballExterior_sdiff_range hr)
    (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (fun _ _ ↦ mem_chart_source _ _)

open Classical in
/-- The preferred chart of the exterior atlas is a collar chart on the coordinate sphere and
an ambient half-space chart away from it. -/
theorem ballExteriorChartedSpaceOfHalfSpace_chartAt (hφ : IsOpenEmbedding φ)
    (hr : 0 < r) (x : TauCeti.ballExterior φ r) :
    letI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    chartAt (EuclideanHalfSpace (n + 1)) x =
      if h : (x : X) ∈ range (fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) then
        IsBicollar.collarChart (n := n)
          (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
          (hφ.isBicollar_sphereBicollar hr) h.choose
      else IsBicollar.offRangeChart (n := n) (hφ.isOpen_ballExterior_sdiff_range hr) x h
        (chartAt (EuclideanHalfSpace (n + 1)) (x : X)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
  apply IsBicollar.sideChartedSpaceOfCharts_chartAt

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
    (IsBicollar.isManifold_sideChartedSpaceOfCharts (hφ.isBicollar_sphereBicollar hr) hbd
      (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
      (hφ.isOpen_ballExterior_sdiff_range hr)
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (fun _ _ ↦ mem_chart_source _ _)
      (fun _ _ ↦ contMDiffOn_chart) (fun _ _ ↦ contMDiffOn_chart_symm))

/-- If `X` is a `C^k` manifold with boundary and the open embedding `φ` is `C^k`, then the
inclusion of the exterior into `X` is `C^k` for `ballExteriorChartedSpaceOfHalfSpace`. -/
theorem contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : ContMDiff 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hr : 0 < r) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (Subtype.val : TauCeti.ballExterior φ r → X) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : IsManifold (𝓡 n) k (S E) := IsManifold.of_le le_top
  have hbd := TauCeti.contMDiff_sphereBicollar (n := n) (r := r) hφd
  simpa only [ballExteriorChartedSpaceOfHalfSpace] using
    (IsBicollar.contMDiff_subtypeVal_sideChartedSpaceOfCharts (hφ.isBicollar_sphereBicollar hr) hbd
      (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
      (hφ.isOpen_ballExterior_sdiff_range hr)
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
    (IsBicollar.boundary_sideChartedSpaceOfCharts (D := (𝓡∂ (n + 1)).boundary X)
      (hφ.isBicollar_sphereBicollar hr)
      (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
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
    (IsBicollar.interior_sideChartedSpaceOfCharts (D := (𝓡∂ (n + 1)).boundary X)
      (hφ.isBicollar_sphereBicollar hr)
      (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
      (hφ.isOpen_ballExterior_sdiff_range hr)
      (fun x _ ↦ chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (fun _ _ ↦ mem_chart_source _ _)
      (fun x _ ↦ (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
        (e := chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (mem_chart_source _ _)).symm))

omit [T2Space X] in
/-- The coordinate ball does not meet the ambient boundary, by invariance of domain. -/
private theorem boundary_subset_ballExterior (hφ : IsOpenEmbedding φ) :
    (𝓡∂ (n + 1)).boundary X ⊆ TauCeti.ballExterior φ r := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  intro x hx
  rw [TauCeti.mem_ballExterior]
  rintro ⟨y, -, rfl⟩
  exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
    (hφ.continuous.continuousOn.isInteriorPoint_of_injOn (I := 𝓘(ℝ, E)) (I' := 𝓡∂ (n + 1))
      (by rw [Fact.out (p := Module.finrank ℝ E = n + 1), finrank_euclideanSpace_fin])
      Filter.univ_mem hφ.injective.injOn BoundarylessManifold.isInteriorPoint) hx

/-- For an open embedding `φ` into a manifold with boundary `X` and a radius `r > 0`, this is the
diffeomorphism, of every regularity `k`, from the boundary of `TauCeti.ballExterior φ r` to
`∂X ⊕ Metric.sphere 0 1`. Its inverse is the inclusion on `∂X` and `u ↦ φ (r • u)` on the
sphere. -/
def boundaryBallExteriorDiffeomorphSum (hφ : IsOpenEmbedding φ)
    (hr : 0 < r) (k : WithTop ℕ∞) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      (↥((𝓡∂ (n + 1)).boundary X) ⊕ Metric.sphere (0 : E) 1) :=
  haveI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  (hφ.isBicollar_sphereBicollar hr).boundarySideDiffeomorphSum
    (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
    (hφ.isOpen_ballExterior_sdiff_range hr)
    (boundary_subset_ballExterior hφ) k

/-- The inverse of `boundaryBallExteriorDiffeomorphSum` on the ambient-boundary summand is the
original point, viewed in the exterior. -/
@[simp]
theorem coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inl (hφ : IsOpenEmbedding φ)
    (hr : 0 < r) (k : WithTop ℕ∞)
    (x : (𝓡∂ (n + 1)).boundary X) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    ((boundaryBallExteriorDiffeomorphSum (n := n) hφ hr k).symm (.inl x)).val.val = x.val := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact (hφ.isBicollar_sphereBicollar hr).coe_boundarySideDiffeomorphSum_symm_apply_inl
    (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
    (hφ.isOpen_ballExterior_sdiff_range hr)
    (boundary_subset_ballExterior hφ) k x

/-- The inverse of `boundaryBallExteriorDiffeomorphSum` on the sphere summand is `φ (r • u)`. -/
@[simp]
theorem coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inr (hφ : IsOpenEmbedding φ)
    (hr : 0 < r) (k : WithTop ℕ∞)
    (u : Metric.sphere (0 : E) 1) :
    letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
    ((boundaryBallExteriorDiffeomorphSum (n := n) hφ hr k).symm (.inr u)).val.val =
      φ (r • (u : E)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact (hφ.isBicollar_sphereBicollar hr).coe_boundarySideDiffeomorphSum_symm_apply_inr
    (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
    (hφ.isOpen_ballExterior_sdiff_range hr)
    (boundary_subset_ballExterior hφ) k u

/-- If `q` is explicitly `φ (r • u)`, then `boundaryBallExteriorDiffeomorphSum` returns
`.inr u`. -/
theorem boundaryBallExteriorDiffeomorphSum_apply_of_eq (hφ : IsOpenEmbedding φ)
    (hr : 0 < r) (k : WithTop ℕ∞)
    (q : letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
      (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r))
    (u : Metric.sphere (0 : E) 1) (hu : (q.val.val : X) = φ (r • (u : E))) :
    boundaryBallExteriorDiffeomorphSum (n := n) hφ hr k q = .inr u := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact (hφ.isBicollar_sphereBicollar hr).boundarySideDiffeomorphSum_apply_of_eq
    (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
    (hφ.isOpen_ballExterior_sdiff_range hr)
    (boundary_subset_ballExterior hφ) k q u hu

/-- On a point `q` of the ambient boundary, `boundaryBallExteriorDiffeomorphSum` returns
`.inl ⟨_, hx⟩`, with the supplied boundary witness `hx`. -/
theorem boundaryBallExteriorDiffeomorphSum_apply_of_mem_boundary (hφ : IsOpenEmbedding φ)
    (hr : 0 < r) (k : WithTop ℕ∞)
    (q : letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr
      (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r))
    (hx : (q.val.val : X) ∈ (𝓡∂ (n + 1)).boundary X) :
    boundaryBallExteriorDiffeomorphSum (n := n) hφ hr k q = .inl ⟨q.val.val, hx⟩ := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact (hφ.isBicollar_sphereBicollar hr).boundarySideDiffeomorphSum_apply_of_mem_boundary
    (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)
    (hφ.isOpen_ballExterior_sdiff_range hr)
    (boundary_subset_ballExterior hφ) k q hx

/-- The boundary of the exterior is nonempty for `ballExteriorChartedSpaceOfHalfSpace`: it contains
the coordinate sphere. -/
theorem nonempty_boundary_ballExteriorChartedSpaceOfHalfSpace (hφ : IsOpenEmbedding φ)
    (hr : 0 < r) :
    letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
    Nonempty ((𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r)) := by
  let := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (R := ℝ) (n := n) Fact.out
  obtain ⟨u, hu⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have hm : φ (r • u) ∈ TauCeti.ballExterior φ r := by
    rw [TauCeti.mem_ballExterior, hφ.injective.mem_set_image, mem_ball_zero_iff, norm_smul,
      mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg hr.le]
    exact lt_irrefl r
  refine ⟨⟨φ (r • u), hm⟩, ?_⟩
  rw [boundary_ballExteriorChartedSpaceOfHalfSpace hφ hr]
  exact mem_union_left _ ⟨⟨u, hu⟩, rfl⟩

end Topology.IsOpenEmbedding
