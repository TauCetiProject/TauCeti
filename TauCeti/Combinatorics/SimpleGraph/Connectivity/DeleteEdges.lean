/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Infinite components after deleting edges

Deleting a set `s` of edges from a simple graph `G` can only split connected components: a vertex
reachable from `v` in `G` is still reachable in `G.deleteEdges s`, either from `v` or from an end
of a deleted edge. When `s` is finite, an infinite connected component of `G` is therefore covered
by finitely many components of `G.deleteEdges s`, one of which is infinite. Since
`G.deleteEdges s ≤ G`, the graph `G` has an infinite connected component exactly when
`G.deleteEdges s` does.

In percolation, where the connected components of the random graph of open edges are the open
clusters, this says that the existence of an infinite open cluster does not depend on the states
of finitely many edges.

## Main results

* `SimpleGraph.Reachable.reachable_deleteEdges_or_exists_reachable_deleteEdges`: after deleting
  the edges of `s`, a vertex reachable from `v` is reachable from `v` or from an end of an edge
  of `s`.
* `SimpleGraph.exists_supp_infinite_deleteEdges_iff`: deleting finitely many edges neither
  creates nor destroys an infinite connected component.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)} {v x : V}

/-- After the edges of `s` are deleted, every vertex reachable from `v` is still reachable from
`v` or from an end of an edge of `s`. -/
theorem Reachable.reachable_deleteEdges_or_exists_reachable_deleteEdges (h : G.Reachable v x) :
    (G.deleteEdges s).Reachable v x ∨ ∃ e ∈ s, ∃ y ∈ e, (G.deleteEdges s).Reachable y x := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .inl .rfl
  | @cons a b _ hab _ ih =>
    refine ih.elim (fun hb => ?_) .inr
    by_cases he : s(a, b) ∈ s
    · -- The first step crosses a deleted edge, and the rest of the walk starts at its end `b`.
      exact .inr ⟨_, he, b, Sym2.mem_mk_right a b, hb⟩
    · exact .inl ((deleteEdges_adj.2 ⟨hab, he⟩).reachable.trans hb)

open ConnectedComponent in
/-- Deleting finitely many edges neither creates nor destroys an infinite connected component. -/
theorem exists_supp_infinite_deleteEdges_iff (hs : s.Finite) :
    (∃ v, ((G.deleteEdges s).connectedComponentMk v).supp.Infinite) ↔
      ∃ v, (G.connectedComponentMk v).supp.Infinite := by
  classical
  refine ⟨fun ⟨v, hv⟩ => ⟨v, hv.mono <| connectedComponentMk_supp_subset_supp
    (G.deleteEdges_le s) _ (mem_supp_connectedComponentMk_iff.2 .rfl)⟩, fun ⟨v, hv⟩ => ?_⟩
  by_contra! hfin
  -- The component of `v` in `G` lies in the components of `v` and of the ends of the edges of `s`
  -- in `G.deleteEdges s`: finitely many finite sets.
  have hT : (⋃ e ∈ s, {y | y ∈ e}).Finite := hs.biUnion fun e _ =>
    e.toFinset.finite_toSet.subset fun y hy => Sym2.mem_toFinset.2 hy
  refine hv (((hT.insert v).biUnion fun y _ => hfin y).subset fun x hx => ?_)
  rw [Set.mem_iUnion₂]
  obtain h | ⟨e, he, y, hy, h⟩ :=
    (mem_supp_connectedComponentMk_iff.1 hx).reachable_deleteEdges_or_exists_reachable_deleteEdges
  · exact ⟨v, Set.mem_insert v _, mem_supp_connectedComponentMk_iff.2 h⟩
  · exact ⟨y, Set.mem_insert_of_mem v (Set.mem_iUnion₂.2 ⟨e, he, hy⟩),
      mem_supp_connectedComponentMk_iff.2 h⟩

end SimpleGraph
