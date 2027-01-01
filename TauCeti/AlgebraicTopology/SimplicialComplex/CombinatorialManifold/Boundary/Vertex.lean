/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary

import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Discrete
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.PL
import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph
import TauCeti.Geometry.Manifold.Boundary.ProductHalfSpace.Basic

/-!
# Topological boundary at vertices of a combinatorial manifold

The realization of a zero-dimensional combinatorial manifold is discrete and has empty
boundary. In positive dimension, PL charts on open vertex stars send a vertex with a sphere
link to positive height and a vertex with a ball link to height zero. Topological invariance
of the boundary transfers these boundary criteria to any real model with corners on the
realization.

## Main results

In the namespace `PreAbstractSimplicialComplex.IsCombinatorialManifold`:

* `isBoundaryPoint_vertex_iff` identifies the topological boundary at the vertices with membership
  of the singleton face in the combinatorial boundary.
* `manifoldBoundary_eq_bot_of_boundarylessManifold`: if the realization is a manifold without
  boundary, then the combinatorial boundary is void.
-/

public section

open AbstractSimplicialComplex TauCeti
open scoped Manifold

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {n : ℕ}

variable [DecidableEq ι]

private theorem mem_boundary_vertex_iff_halfSpace
    [ChartedSpace {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} (Realization K)]
    (v : ι) (hlink : IsCombinatorialSphere (link K.toPreAbstractSimplicialComplex {v}) n ∨
      IsCombinatorialBall (link K.toPreAbstractSimplicialComplex {v}) n) :
    vertex K v ∈ (modelWithCornersHalfSpace (Fin n → ℝ)).boundary (Realization K) ↔
      ({v} : Finset ι) ∈ manifoldBoundary K.toPreAbstractSimplicialComplex := by
  rw [singleton_mem_manifoldBoundary_iff]
  have hv : vertex K v ∈ openStarRealization K v := by
    simp [K.mem_openStarRealization_iff_mem_support]
  rcases hlink with hs | hb
  · obtain ⟨c, hsource, hpos, -⟩ := hs.exists_openPartialHomeomorph_openStar_halfSpace_isPL
    have hvc : vertex K v ∈ c.source := hsource.symm ▸ hv
    rw [mem_boundary_modelWithCornersHalfSpace_iff hvc]
    exact iff_of_false (ne_of_gt (hpos _ (c.map_source hvc)))
      (fun ⟨_, hball⟩ => hs.not_isCombinatorialBall hball)
  · obtain ⟨c, hsource, -, hzero, -⟩ := hb.exists_openPartialHomeomorph_openStar_isPL
    have hvc : vertex K v ∈ c.source := hsource.symm ▸ hv
    rw [mem_boundary_modelWithCornersHalfSpace_iff hvc, hzero]
    exact iff_of_true rfl ⟨n, hb⟩

/-- A vertex of a combinatorial manifold is a topological boundary point exactly when its
singleton face lies in the combinatorial boundary, for any real model with corners on the
realization. -/
theorem IsCombinatorialManifold.isBoundaryPoint_vertex_iff
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [ChartedSpace H (Realization K)]
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex n)
    (I : ModelWithCorners ℝ E H) (v : ι) :
    I.IsBoundaryPoint (vertex K v) ↔
      ({v} : Finset ι) ∈ manifoldBoundary K.toPreAbstractSimplicialComplex := by
  have hmem : vertex K v ∈ I.boundary (Realization K) ↔ I.IsBoundaryPoint (vertex K v) := by
    rw [ModelWithCorners.boundary, Set.mem_ofPred_eq]
  rw [← hmem]
  cases n with
  | zero =>
    let := hK.discreteTopology_realization
    let := ChartedSpace.ofDiscreteTopology (M := Realization K) (H := EuclideanSpace ℝ (Fin 0))
    simp only [← (𝓡 0).boundary_eq_boundary (M := Realization K) I,
      ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 0), Set.mem_empty_iff_false,
      hK.manifoldBoundary_eq_bot_of_zero, notMem_bot]
  | succ n =>
    obtain ⟨C, -⟩ := hK.exists_chartedSpace_hasGroupoid_PLGroupoid
    let := C
    rw [← (modelWithCornersHalfSpace (Fin n → ℝ)).boundary_eq_boundary (M := Realization K) I]
    exact mem_boundary_vertex_iff_halfSpace v
      (isCombinatorialManifold_succ_iff.mp hK (K.singleton_mem v))

/-- If the realization of a combinatorial manifold is a topological manifold without boundary, for
any real model with corners, then its combinatorial boundary is void. -/
theorem IsCombinatorialManifold.manifoldBoundary_eq_bot_of_boundarylessManifold
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [ChartedSpace H (Realization K)]
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex n)
    (I : ModelWithCorners ℝ E H) [BoundarylessManifold I (Realization K)] :
    manifoldBoundary K.toPreAbstractSimplicialComplex = ⊥ := by
  refine eq_bot_iff.2 fun s hs ↦ ?_
  obtain ⟨v, hv⟩ := ((manifoldBoundary K.toPreAbstractSimplicialComplex).isRelLowerSet_faces hs).1
  have hvb := (hK.isBoundaryPoint_vertex_iff I v).2 (singleton_mem_of_mem hs hv)
  exact absurd hvb
    ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 BoundarylessManifold.isInteriorPoint)

end PreAbstractSimplicialComplex
