/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ChartedSpace

import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.PL.HalfSpace
import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph

/-!
# Topological boundary at vertices of a combinatorial manifold

The PL charts on open vertex stars send a vertex with a sphere link to positive height and a
vertex with a ball link to height zero. Topological invariance of the boundary transfers this
test to any real model with corners on the realization.

## Main result

* `PreAbstractSimplicialComplex.IsCombinatorialManifold.isBoundaryPoint_vertex_iff` identifies
  the topological boundary at the vertices with membership of the singleton face in the
  combinatorial boundary.
-/

public section

open AbstractSimplicialComplex TauCeti
open scoped Manifold

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {n : ℕ}

private theorem isBoundaryPoint_iff_chart_height_zero
    [ChartedSpace (EuclideanHalfSpace (n + 1)) (Realization K)]
    (c : OpenPartialHomeomorph (Realization K) {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2})
    {x : Realization K} (hx : x ∈ c.source) :
    (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ (c x).val.2 = 0 := by
  rw [c.isBoundaryPoint_iff (𝓡∂ (n + 1)) (modelWithCornersHalfSpace (Fin n → ℝ))
      (by simp [Module.finrank_prod]) hx,
    ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply]
  exact modelWithCornersHalfSpace_mem_frontier_range_iff (c x)

variable [DecidableEq ι]

private theorem isBoundaryPoint_vertex_iff_halfSpace
    [ChartedSpace (EuclideanHalfSpace (n + 1)) (Realization K)]
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex (n + 1)) (v : ι) :
    (𝓡∂ (n + 1)).IsBoundaryPoint (vertex K v) ↔
      ({v} : Finset ι) ∈ manifoldBoundary K.toPreAbstractSimplicialComplex := by
  rw [hK.singleton_mem_manifoldBoundary_iff]
  have hv : vertex K v ∈ openStarRealization K v := by
    simp [K.mem_openStarRealization_iff_mem_support]
  rcases isCombinatorialManifold_succ_iff.mp hK (K.singleton_mem v) with hs | hb
  · obtain ⟨c, hsource, hpos, -⟩ := hs.exists_openPartialHomeomorph_openStar_halfSpace_isPL
    have hvc : vertex K v ∈ c.source := hsource.symm ▸ hv
    rw [isBoundaryPoint_iff_chart_height_zero c hvc]
    exact iff_of_false (ne_of_gt (hpos _ (c.map_source hvc))) hs.not_isCombinatorialBall
  · obtain ⟨c, hsource, -, hzero, -⟩ := hb.exists_openPartialHomeomorph_openStar_isPL
    have hvc : vertex K v ∈ c.source := hsource.symm ▸ hv
    rw [isBoundaryPoint_iff_chart_height_zero c hvc, hzero]
    exact iff_of_true rfl hb

/-- A vertex of a positive-dimensional combinatorial manifold is a topological boundary point
exactly when its singleton face lies in the combinatorial boundary, for any real model with
corners on the realization. -/
theorem IsCombinatorialManifold.isBoundaryPoint_vertex_iff
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [ChartedSpace H (Realization K)]
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex (n + 1))
    (I : ModelWithCorners ℝ E H) (v : ι) :
    I.IsBoundaryPoint (vertex K v) ↔
      ({v} : Finset ι) ∈ manifoldBoundary K.toPreAbstractSimplicialComplex := by
  let := hK.realizationChartedSpace
  have hboundary : (𝓡∂ (n + 1)).boundary (Realization K) = I.boundary (Realization K) :=
    (Set.image_id _).symm.trans
      ((Homeomorph.refl (Realization K)).image_boundary (𝓡∂ (n + 1)) I)
  change vertex K v ∈ I.boundary (Realization K) ↔ _
  rw [← hboundary]
  exact isBoundaryPoint_vertex_iff_halfSpace hK v

end PreAbstractSimplicialComplex
