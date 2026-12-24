/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.HomotopyEquiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Link

/-!
# Deleting a vertex of the solid triangle

In the solid triangle on `Fin 3`, the link of the vertex `2` is the edge `{0, 1}`, which is
collapsible. Deleting the vertex `2` therefore does not change the homotopy type: the inclusion of
the polyhedron of the edge `{0, 1}` (the deletion) into the polyhedron of the triangle is a homotopy
equivalence. The collapse behind it removes the triangle and the two edges at `2` in several
elementary collapses, and is found by `collapsesTo_deletion_vertex_of_collapsible_link`.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.TriangleMinusVertex

/-- The solid triangle on `Fin 3`. -/
abbrev triangle : _root_.PreAbstractSimplicialComplex (Fin 3) := simplex Finset.univ

/-- The link of the vertex `2` in the triangle is the edge `{0, 1}`. -/
theorem link_triangle_two : link triangle {2} = simplex {0, 1} := by
  rw [link_simplex (Finset.subset_univ _)]
  congr 1

/-- The deletion of the vertex `2` is the edge `{0, 1}`. -/
theorem deletion_triangle_two : deletion triangle {2} = simplex {0, 1} := by
  refine SetLike.ext fun ω => ?_
  rw [mem_deletion, mem_simplex, mem_simplex]
  revert ω
  decide

/-- **The edge `{0, 1}` is a homotopy equivalent subpolyhedron of the solid triangle**: the
inclusion is a homotopy equivalence, inside the realization of the full complex on `Fin 3`. -/
theorem nonempty_homotopyEquiv_edge :
    Nonempty (ContinuousMap.HomotopyEquiv
      {x : _root_.AbstractSimplicialComplex.Realization
        (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) | x.val.support ∈ simplex {0, 1}}
      {x : _root_.AbstractSimplicialComplex.Realization
        (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) | x.val.support ∈ triangle}) := by
  rw [← deletion_triangle_two]
  exact nonempty_homotopyEquiv_deletion_singleton_of_collapsible_link
    (link_triangle_two ▸ collapsible_simplex (by simp))
    (PreAbstractSimplicialComplex.le_top triangle)

end TauCeti.TriangleMinusVertex
