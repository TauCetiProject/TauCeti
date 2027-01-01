/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Erasing the edges at a vertex

This file supplements `Mathlib.Combinatorics.SimpleGraph.DeleteEdges` with the effect of
`SimpleGraph.deleteIncidenceSet`, which erases the edges at a vertex `v`, on the isolated vertices
of a graph: it makes `v` isolated, it isolates exactly the vertices whose only neighbour is `v`,
and it changes nothing when `v` is already isolated.

## Main results

* `SimpleGraph.isIsolated_deleteIncidenceSet_self`: erasing the edges at `v` makes `v` isolated;
* `SimpleGraph.IsIsolated.deleteIncidenceSet_eq`: erasing the edges at an isolated vertex changes
  nothing;
* `SimpleGraph.isIsolated_deleteIncidenceSet_iff`: a vertex `w ≠ v` is isolated after erasing the
  edges at `v` exactly when it was isolated or its only neighbour was `v`.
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

end SimpleGraph
