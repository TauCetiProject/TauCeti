/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Adding and erasing edges

This file supplements `Mathlib.Combinatorics.SimpleGraph.DeleteEdges` with the effect of
`SimpleGraph.deleteIncidenceSet`, which erases the edges at a vertex `v`, on the isolated vertices
of a graph: it makes `v` isolated, it isolates exactly the vertices whose only neighbour is `v`,
and it changes nothing when `v` is already isolated. Deleting a single edge does not change the
subgraph induced on a set that misses one of its endpoints. An edge added between distinct vertices
joins them, and deleting an edge added between nonadjacent vertices restores the graph.

## Main results

* `SimpleGraph.isIsolated_deleteIncidenceSet_self`: erasing the edges at `v` makes `v` isolated;
* `SimpleGraph.IsIsolated.deleteIncidenceSet_eq`: erasing the edges at an isolated vertex changes
  nothing;
* `SimpleGraph.isIsolated_deleteIncidenceSet_iff`: a vertex `w ≠ v` is isolated after erasing the
  edges at `v` exactly when it was isolated or its only neighbour was `v`;
* `SimpleGraph.induce_deleteEdges_singleton`: deleting the edge `ab` does not change the subgraph
  induced on a set that does not contain both `a` and `b`;
* `SimpleGraph.sup_edge_adj`: distinct vertices `a` and `b` are adjacent after adding the edge `ab`;
* `SimpleGraph.deleteEdges_sup_edge`: adding the edge `ab` between nonadjacent vertices and then
  deleting it changes nothing.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- Erasing the edges at `v` makes `v` isolated. -/
@[simp]
theorem isIsolated_deleteIncidenceSet_self (G : SimpleGraph V) (v : V) :
    (G.deleteIncidenceSet v).IsIsolated v :=
  fun _ h ↦ (deleteIncidenceSet_adj.1 h).2.1 rfl

/-- Erasing the edges at an isolated vertex changes nothing. -/
@[simp]
theorem IsIsolated.deleteIncidenceSet_eq {G : SimpleGraph V} {v : V} (h : G.IsIsolated v) :
    G.deleteIncidenceSet v = G :=
  deleteEdges_eq_self.2 <| Set.disjoint_left.2 fun e he h' ↦
    isIsolated_iff_forall_edgeSet_notMem.1 h e he h'.2

/-- After erasing the edges at `v`, a vertex `w ≠ v` is isolated exactly when it was isolated or
its only neighbour was `v`. -/
theorem isIsolated_deleteIncidenceSet_iff {G : SimpleGraph V} {v w : V} (hw : w ≠ v) :
    (G.deleteIncidenceSet v).IsIsolated w ↔ G.IsIsolated w ∨ G.neighborSet w = {v} := by
  simp only [IsIsolated, deleteIncidenceSet_adj, Set.ext_iff, mem_neighborSet,
    Set.mem_singleton_iff, not_and]
  constructor
  · intro h
    by_cases hwv : G.Adj w v
    · exact .inr fun u ↦ ⟨fun hu ↦ by_contra fun huv ↦ h u hu hw huv, fun huv ↦ huv ▸ hwv⟩
    · exact .inl fun u hu ↦ h u hu hw fun huv ↦ hwv (huv ▸ hu)
  · rintro (h | h) u hu - huv
    · exact h u hu
    · exact huv ((h u).1 hu)

/-- Deleting the edge `ab` does not change the subgraph induced on a set that does not contain both
`a` and `b`. -/
theorem induce_deleteEdges_singleton (G : SimpleGraph V) {a b : V} {s : Set V}
    (h : ¬(a ∈ s ∧ b ∈ s)) : (G.deleteEdges {s(a, b)}).induce s = G.induce s := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [induce_adj, deleteEdges_adj, and_iff_left_iff_imp, Set.mem_singleton_iff, Sym2.eq_iff]
  rintro - (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [h ⟨hx, hy⟩, h ⟨hy, hx⟩]

/-- Distinct vertices are adjacent after adding the edge between them. -/
theorem sup_edge_adj (G : SimpleGraph V) {a b : V} (h : a ≠ b) : (G ⊔ edge a b).Adj a b := by
  simp [edge_adj, h]

/-- Adding an edge between nonadjacent vertices and then deleting it gives back the graph. -/
theorem deleteEdges_sup_edge {G : SimpleGraph V} {a b : V} (h : ¬G.Adj a b) :
    (G ⊔ edge a b).deleteEdges {s(a, b)} = G := by
  rw [deleteEdges_sup, deleteEdges_edge (Set.mem_singleton _), sup_bot_eq, deleteEdges_eq_self]
  simpa using h

end SimpleGraph
