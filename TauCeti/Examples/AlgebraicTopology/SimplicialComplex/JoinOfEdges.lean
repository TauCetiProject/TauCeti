/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.JoinBoundary

/-!
# The join of two edges

The join of two edges (each the standard `1`-simplex on `Fin 2`, a combinatorial `1`-ball with
its two endpoints as boundary) is a tetrahedron, a combinatorial `3`-ball. Its boundary is
`∂e ∗ e ⊔ e ∗ ∂e`: the four triangles, each obtained by dropping one vertex. The tetrahedron itself
is not a boundary face.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.JoinOfEdges

/-- The edge on `Fin 2`. -/
abbrev edge : _root_.PreAbstractSimplicialComplex (Fin 2) := simplex Finset.univ

/-- The join of two edges. -/
abbrev joinEdges : _root_.PreAbstractSimplicialComplex (Fin 2 ⊕ Fin 2) :=
  PreAbstractSimplicialComplex.join edge edge

/-- The edge is a combinatorial `1`-ball. -/
theorem isCombinatorialBall_edge : IsCombinatorialBall edge 1 :=
  isCombinatorialBall_simplex (by simp)

/-- The boundary of the join of two edges. -/
theorem manifoldBoundary_joinEdges :
    manifoldBoundary joinEdges =
      PreAbstractSimplicialComplex.join (simplexBoundary Finset.univ) edge ⊔
        PreAbstractSimplicialComplex.join edge (simplexBoundary Finset.univ) := by
  rw [isCombinatorialBall_edge.manifoldBoundary_join isCombinatorialBall_edge,
    manifoldBoundary_simplex]

/-- The triangle missing the vertex `Sum.inr 1` is a boundary face of the join of two edges. -/
theorem triangle_mem_manifoldBoundary :
    ({Sum.inl 0, Sum.inl 1, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)) ∈
      manifoldBoundary joinEdges := by
  rw [manifoldBoundary_joinEdges, mem_sup]
  refine Or.inr (mem_join_iff.mpr ⟨by simp, Or.inr ?_, Or.inr ?_⟩)
  · rw [mem_simplex]
    exact ⟨by decide, Finset.subset_univ _⟩
  · rw [mem_simplexBoundary]
    exact ⟨by decide, by decide⟩

/-- The whole tetrahedron is not a boundary face of the join of two edges. -/
theorem univ_notMem_manifoldBoundary :
    (Finset.univ : Finset (Fin 2 ⊕ Fin 2)) ∉ manifoldBoundary joinEdges := by
  rw [manifoldBoundary_joinEdges, mem_sup, mem_join_iff, mem_join_iff]
  simp only [Finset.toLeft_univ, Finset.toRight_univ, Finset.univ_neq_empty,
    self_notMem_simplexBoundary, or_self, and_false, false_and, not_false_eq_true]

/-- For a face `σ` of the join of two edges, the boundary of its closed star is the union of the
join of `simplexBoundary σ` with its link and the closed star of `σ` in the boundary of the
tetrahedron, with vertices tagged by membership in `σ`. -/
theorem manifoldBoundary_map_closedStar {σ : Finset (Fin 2 ⊕ Fin 2)} (hσ : σ ∈ joinEdges) :
    manifoldBoundary ((closedStar joinEdges σ).map (TauCeti.partitionEmbedding (· ∈ σ))) =
      join (simplexBoundary σ) (link joinEdges σ) ⊔
        (closedStar (manifoldBoundary joinEdges) σ).map
          (TauCeti.partitionEmbedding (· ∈ σ)) :=
  (isCombinatorialBall_edge.join isCombinatorialBall_edge).isCombinatorialManifold
    |>.manifoldBoundary_map_closedStar hσ

end TauCeti.JoinOfEdges
