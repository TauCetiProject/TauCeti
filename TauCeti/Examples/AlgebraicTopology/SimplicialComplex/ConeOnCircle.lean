/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.JoinBoundary

/-!
# The cone on a triangulated circle

The boundary of the triangle on `Fin 3` is a combinatorial `1`-sphere. Its cone, the join with a
single apex vertex, is a combinatorial `2`-ball (a disc cut into three triangles), and its
boundary is the circle it was coned from: the circle edges are boundary faces, while the edges
through the apex are not.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.ConeOnCircle

/-- The triangulated circle: the boundary of the triangle on `Fin 3`. -/
abbrev circle : _root_.PreAbstractSimplicialComplex (Fin 3) :=
  simplexBoundary Finset.univ

/-- The cone on the triangulated circle, with apex `Sum.inl ()`. -/
abbrev cone : _root_.PreAbstractSimplicialComplex (Unit ⊕ Fin 3) :=
  join (simplex {()}) circle

/-- The triangulated circle is a combinatorial `1`-sphere. -/
theorem isCombinatorialSphere_circle : IsCombinatorialSphere circle 1 :=
  isCombinatorialSphere_simplexBoundary (by simp)

/-- The cone on the circle is a combinatorial `2`-ball: `IsCombinatorialSphere.join_ball`, with
the factors swapped by `map_join_swap`. -/
theorem isCombinatorialBall_cone : IsCombinatorialBall cone 2 := by
  rw [cone, ← map_join_swap]
  exact (isCombinatorialSphere_circle.join_ball
    (isCombinatorialBall_simplex (V := {()}) (n := 0) (by simp))).map _ Sum.swap_injective

/-- The boundary of the cone on the circle is the circle. -/
theorem manifoldBoundary_cone : manifoldBoundary cone = circle.map Sum.inr :=
  isCombinatorialSphere_circle.manifoldBoundary_join_simplex_singleton ()

/-- A circle edge is a boundary edge of the cone. -/
theorem circle_edge_mem_manifoldBoundary :
    ({Sum.inr 0, Sum.inr 1} : Finset (Unit ⊕ Fin 3)) ∈ manifoldBoundary cone := by
  rw [manifoldBoundary_cone, mem_map_iff]
  refine ⟨{0, 1}, ?_, by simp⟩
  rw [mem_simplexBoundary]
  refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => ?_⟩⟩
  have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h ▸ Finset.mem_univ 2
  simp at this

/-- An edge through the apex is not a boundary edge of the cone. -/
theorem apex_edge_notMem_manifoldBoundary :
    ({Sum.inl (), Sum.inr 0} : Finset (Unit ⊕ Fin 3)) ∉ manifoldBoundary cone := by
  rw [manifoldBoundary_cone, mem_map_iff]
  rintro ⟨σ, -, hσ⟩
  have : Sum.inl () ∈ σ.image Sum.inr := hσ ▸ by simp
  simp at this

end TauCeti.ConeOnCircle
