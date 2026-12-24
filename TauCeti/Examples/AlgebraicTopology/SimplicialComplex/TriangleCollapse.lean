/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.EulerChar

/-!
# Collapsing a triangle onto a path and then onto an edge

In the solid triangle on `Fin 3`, the edge `{0, 2}` is a free face of the triangle: the only faces
containing it are itself and the triangle. Deleting this free pair leaves the path with edges
`{0, 1}` and `{1, 2}`. In the path, the vertex `2` is a free face of the edge `{1, 2}`, and
deleting that pair leaves the edge `{0, 1}`, and deleting the free pair `({1}, {0, 1})` leaves the
vertex `0`. A vertex such as `0` is not a free face of the triangle complex, since it lies in two
edges. Each step preserves the Euler characteristic, which is `1`. The boundary of the triangle has
Euler characteristic `3 − 3 = 0`, so it is not collapsible.

This is the roadmap check: the triangle collapses to a vertex by removing the triangle through a
free edge and then two edges, while its boundary is not collapsible.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.TriangleCollapse

/-- The solid triangle on `Fin 3`. -/
abbrev triangle : _root_.PreAbstractSimplicialComplex (Fin 3) := simplex Finset.univ

/-- The path with edges `{0, 1}` and `{1, 2}`: the triangle with the free pair
`({0, 2}, {0, 1, 2})` deleted. -/
abbrev path : _root_.PreAbstractSimplicialComplex (Fin 3) := deletion triangle {0, 2}

/-- The edge `{0, 1}`: the path with the free pair `({2}, {1, 2})` deleted. -/
abbrev edge : _root_.PreAbstractSimplicialComplex (Fin 3) := deletion path {2}

/-- The edge `{0, 2}` is a free face of the triangle. -/
theorem isFreePair_triangle : IsFreePair triangle {0, 2} Finset.univ where
  lower_mem := mem_simplex.mpr ⟨by simp, Finset.subset_univ _⟩
  upper_mem := mem_simplex.mpr ⟨by simp, Finset.subset_univ _⟩
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    clear hω
    revert ω
    decide

/-- The vertex `0` is not a free face of the triangle: it lies in the two edges `{0, 1}` and
`{0, 2}`. -/
theorem not_isFreePair_triangle_zero (τ : Finset (Fin 3)) : ¬ IsFreePair triangle {0} τ := by
  intro h
  have h₁ := h.eq_lower_or_eq_upper (ω := {0, 1}) (mem_simplex.mpr ⟨by simp, Finset.subset_univ _⟩)
    (by decide)
  have h₂ := h.eq_lower_or_eq_upper (ω := {0, 2}) (mem_simplex.mpr ⟨by simp, Finset.subset_univ _⟩)
    (by decide)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd h₁ (by decide)
  · exact absurd h₁ (by decide)
  · exact absurd h₂ (by decide)
  · exact absurd (h₁.trans h₂.symm) (by decide)

/-- The vertex `2` is a free face of the edge `{1, 2}` in the path. -/
theorem isFreePair_path : IsFreePair path {2} {1, 2} where
  lower_mem := mem_deletion.mpr ⟨mem_simplex.mpr ⟨by simp, Finset.subset_univ _⟩, by decide⟩
  upper_mem := mem_deletion.mpr ⟨mem_simplex.mpr ⟨by simp, Finset.subset_univ _⟩, by decide⟩
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    have hω' := (mem_deletion.mp hω).2
    clear hω
    revert ω
    decide

/-- The triangle collapses onto the edge `{0, 1}` in two elementary collapses. -/
theorem collapsesTo_edge : CollapsesTo triangle edge :=
  (CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair isFreePair_triangle rfl)).tail
    (ElementaryCollapsesTo.of_isFreePair isFreePair_path rfl)

/-- The path has Euler characteristic `1`, like the triangle it was collapsed from. -/
theorem eulerChar_path : path.eulerChar = 1 := by
  rw [(ElementaryCollapsesTo.of_isFreePair isFreePair_triangle rfl).eulerChar_eq,
    (collapsible_simplex (by simp)).eulerChar_eq_one]

/-- The edge has Euler characteristic `1`. -/
theorem eulerChar_edge : edge.eulerChar = 1 := by
  rw [collapsesTo_edge.eulerChar_eq, (collapsible_simplex (by simp)).eulerChar_eq_one]

/-- The vertex `1` is a free face of the edge `{0, 1}`. -/
theorem isFreePair_edge : IsFreePair edge {1} {0, 1} where
  lower_mem := mem_deletion.mpr ⟨mem_deletion.mpr ⟨mem_simplex.mpr ⟨by simp, Finset.subset_univ _⟩,
    by decide⟩, by decide⟩
  upper_mem := mem_deletion.mpr ⟨mem_deletion.mpr ⟨mem_simplex.mpr ⟨by simp, Finset.subset_univ _⟩,
    by decide⟩, by decide⟩
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    have h₂ := (mem_deletion.mp hω).2
    have h₁ := (mem_deletion.mp (mem_deletion.mp hω).1).2
    clear hω
    revert ω
    decide

/-- **The triangle is collapsed to the vertex `0`** by removing the triangle through the free edge
`{0, 2}`, then the edges `{1, 2}` and `{0, 1}`. -/
theorem collapsesTo_point : CollapsesTo triangle (point 0) := by
  refine collapsesTo_edge.tail (ElementaryCollapsesTo.of_isFreePair isFreePair_edge ?_)
  refine SetLike.ext fun ω => ?_
  rw [mem_point, mem_deletion, mem_deletion, mem_deletion, mem_simplex]
  revert ω
  decide

/-- The boundary of the triangle has Euler characteristic `0`. -/
theorem eulerChar_triangleBoundary :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).eulerChar = 0 := by
  have hfaces : (simplexBoundary (Finset.univ : Finset (Fin 3))).faces =
      ↑(Finset.univ.filter fun σ : Finset (Fin 3) => σ.Nonempty ∧ σ ⊂ Finset.univ) := by
    ext σ
    rw [mem_faces, mem_simplexBoundary]
    simp
  rw [eulerChar_def, hfaces, finsum_mem_coe_finset]
  decide

/-- **The boundary of the triangle is not collapsible**: its Euler characteristic is `0`, while a
collapsible complex has Euler characteristic `1`. -/
theorem not_collapsible_triangleBoundary :
    ¬ Collapsible (simplexBoundary (Finset.univ : Finset (Fin 3))) := fun h => by
  simpa [eulerChar_triangleBoundary] using h.eulerChar_eq_one

end TauCeti.TriangleCollapse
