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

/-- The triangulated circle is a combinatorial `1`-sphere. -/
theorem isCombinatorialSphere_circle : IsCombinatorialSphere circle 1 :=
  isCombinatorialSphere_simplexBoundary (by simp)

/-- The cone on the circle is a combinatorial `2`-ball. -/
theorem isCombinatorialBall_cone : IsCombinatorialBall (cone circle) 2 := by
  rw [cone_eq_join]
  have hpoint : IsCombinatorialBall
      (⊤ : _root_.PreAbstractSimplicialComplex PUnit) 0 := by
    rw [← simplex_univ]
    exact isCombinatorialBall_simplex (by simp)
  exact isCombinatorialSphere_circle.join_ball hpoint

/-- The boundary of the cone on the circle is the circle. -/
theorem manifoldBoundary_cone : manifoldBoundary (cone circle) = circle.map Sum.inl :=
  isCombinatorialSphere_circle.manifoldBoundary_cone

/-- A circle edge is a boundary edge of the cone. -/
theorem circle_edge_mem_manifoldBoundary :
    ({Sum.inl 0, Sum.inl 1} : Finset (Fin 3 ⊕ PUnit)) ∈ manifoldBoundary (cone circle) := by
  rw [manifoldBoundary_cone, mem_map_iff]
  refine ⟨{0, 1}, ?_, by simp⟩
  rw [mem_simplexBoundary]
  refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => ?_⟩⟩
  have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h ▸ Finset.mem_univ 2
  simp at this

/-- An edge through the apex is not a boundary edge of the cone. -/
theorem apex_edge_notMem_manifoldBoundary :
    ({Sum.inr PUnit.unit, Sum.inl 0} : Finset (Fin 3 ⊕ PUnit)) ∉
      manifoldBoundary (cone circle) := by
  rw [manifoldBoundary_cone, mem_map_iff]
  rintro ⟨σ, -, hσ⟩
  have : Sum.inr PUnit.unit ∈ σ.image Sum.inl := hσ ▸ by simp
  simp at this

end TauCeti.ConeOnCircle
