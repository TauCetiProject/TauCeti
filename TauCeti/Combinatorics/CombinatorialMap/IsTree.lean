/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
import TauCeti.Combinatorics.CombinatorialMap.Connectivity

/-!
# Trees among combinatorial maps

All maps in this file have finitely many darts. Such a combinatorial map is a *tree* when it is
planar with one face. Euler's inequality says that a connected map has at most one vertex more than
edges. It is a tree exactly when it has one vertex more than edges.

This gives a criterion to recognize a tree: a connected map with `n` edges is a tree if some
function on its darts is invariant under the rotation and takes at least `n + 1` values. It applies
to maps with one face, which are connected by
`TauCeti.CombinatorialMap.isConnected_of_faceCount_eq_one`.

A tree has at least one edge here, since a map with no dart has no face.

## Main definitions

* `TauCeti.CombinatorialMap.IsTree`: planar with one face.

## Main statements

* `TauCeti.CombinatorialMap.isTree_iff_vertexCount_eq`: a map is a tree iff it is connected
  and has one vertex more than edges.
* `TauCeti.CombinatorialMap.isTree_of_edgeCount_lt_ncard_range`: the criterion by a function on the
  darts that is invariant under the rotation.
* `TauCeti.CombinatorialMap.IsTree.isTree_graph`: the graph of a tree is a tree.
* `TauCeti.CombinatorialMap.isTree_transport_iff`: being a tree does not depend on the names of the
  darts.
-/

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D] {M : CombinatorialMap D}

variable (M) in
/-- A combinatorial map on finitely many darts is a *tree* when it is planar with one face. -/
def IsTree : Prop := M.IsPlanar ∧ M.faceCount = 1

/-- A map is a tree iff it is planar with one face. -/
theorem isTree_iff : M.IsTree ↔ M.IsPlanar ∧ M.faceCount = 1 := Iff.rfl

/-- A map on finitely many darts is a tree iff it is connected and has one vertex more than edges.
-/
theorem isTree_iff_vertexCount_eq :
    M.IsTree ↔ M.IsConnected ∧ M.vertexCount = M.edgeCount + 1 := by
  rw [isTree_iff, isPlanar_iff, and_assoc]
  refine and_congr_right fun h ↦ ?_
  have hχ := h.eulerChar_le_two
  have := h.nonempty
  have hF := M.faceCount_pos
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount] at hχ ⊢
  omega

/-- A tree is planar. -/
theorem IsTree.isPlanar (h : M.IsTree) : M.IsPlanar := h.1

/-- A tree has one face. -/
theorem IsTree.faceCount_eq_one (h : M.IsTree) : M.faceCount = 1 := h.2

/-- All darts of a tree lie in its one face. -/
theorem IsTree.faceOf_eq (h : M.IsTree) (d d' : D) : M.faceOf d = M.faceOf d' :=
  have : Subsingleton M.Face :=
    Finite.card_le_one_iff_subsingleton.1 (by rw [natCard_face, h.faceCount_eq_one])
  Subsingleton.elim _ _

/-- A tree has one vertex more than edges. -/
theorem IsTree.vertexCount_eq (h : M.IsTree) : M.vertexCount = M.edgeCount + 1 :=
  (isTree_iff_vertexCount_eq.1 h).2

/-- The graph of a combinatorial map that is a tree is a tree. The converse fails, since the graph
forgets loops and the multiplicities of multiple edges. -/
theorem IsTree.isTree_graph (h : M.IsTree) : M.graph.IsTree := by
  have hconn := h.isPlanar.isConnected.graph_connected
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
  have h₁ := hconn.card_vert_le_card_edgeSet_add_one
  have h₂ := M.ncard_edgeSet_graph_le_edgeCount
  have h₃ := h.vertexCount_eq
  rw [natCard_vertex] at h₁ ⊢
  rw [Nat.card_coe_set_eq] at h₁ ⊢
  omega

/-- **Recognizing a tree.** If a function on the darts of a connected map with finitely many darts
is invariant under the rotation and has more values than the map has edges, then the map is a tree.
-/
theorem isTree_of_edgeCount_lt_ncard_range {X : Type*} {f : D → X} (h : M.IsConnected)
    (hf : ∀ d, f (M.σ d) = f d) (hcard : M.edgeCount < (Set.range f).ncard) : M.IsTree :=
  isTree_iff_vertexCount_eq.2 ⟨h, le_antisymm h.vertexCount_le_edgeCount_add_one
    (Nat.succ_le_of_lt (hcard.trans_le (by
      rw [vertexCount_def]
      exact M.σ.ncard_range_le_orbitCount hf)))⟩

variable (M) in
/-- Transport along a bijection of the darts preserves trees. -/
@[simp]
theorem isTree_transport_iff {D' : Type*} [Finite D'] (e : D ≃ D') :
    (M.transport e).IsTree ↔ M.IsTree := by
  simp [isTree_iff]

end CombinatorialMap

end TauCeti
