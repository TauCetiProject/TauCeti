/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Spanning trees of connected graphs with one cycle

A connected graph with as many edges as vertices has one edge more than a tree on the same
vertices, and exactly one cycle. Its spanning trees are obtained by deleting one edge, and the edge
may be any edge that is not a bridge, that is, any edge of the cycle. So the spanning trees of such
a graph correspond to the edges of its cycle.

The condition is stated by counting, as `#G.edgeFinset = Fintype.card V` for a preconnected graph
`G` on a finite vertex type `V`. On an empty vertex type there are neither edges nor spanning
trees, and the results hold as well. The first examples are the cycle graphs: `C_n` has `n` spanning
trees for `n ≥ 3`, each of them `C_n` without one of its edges.

## Main results

* `SimpleGraph.erase_edgeFinset_mem_spanningTrees_iff`: in a preconnected graph with as many edges
  as vertices, deleting an edge leaves a spanning tree exactly when the edge is not a bridge.
* `SimpleGraph.spanningTrees_eq_image_erase`: the spanning trees of such a graph are the graphs
  left by deleting an edge that is not a bridge.
* `SimpleGraph.Walk.IsCycle.mem_edges_iff_not_isBridge`: the edges of such a graph that are not
  bridges are the edges of its cycle.
* `SimpleGraph.numSpanningTrees_cycleGraph`: `C_n` has `n` spanning trees for `n ≥ 3`.

## References

* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, §1.5.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- In a preconnected graph with as many edges as vertices, deleting an edge leaves a spanning tree
exactly when the edge is not a bridge. -/
theorem erase_edgeFinset_mem_spanningTrees_iff [DecidableEq V] (hG : G.Preconnected)
    (hcard : #G.edgeFinset = Fintype.card V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.edgeFinset.erase e ∈ G.spanningTrees ↔ ¬G.IsBridge e := by
  rw [mem_spanningTrees, coe_erase, coe_edgeFinset, ← deleteEdges_fromEdgeSet, fromEdgeSet_edgeSet]
  constructor
  · rintro ⟨-, hT⟩ hb
    induction e with | _ x y
    exact isBridge_iff.1 hb (hT.connected.preconnected x y)
  · refine fun hb => ⟨erase_subset _ _, isTree_iff_connected_and_card.2
      ⟨hG.connected_deleteEdges_of_not_isBridge hb, ?_⟩⟩
    have he' := mem_edgeFinset.2 he
    rw [edgeSet_deleteEdges, ← coe_edgeFinset, ← coe_erase, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, card_erase_add_one he', hcard, Nat.card_eq_fintype_card]

/-- **Spanning trees of a graph with one cycle.** The spanning trees of a preconnected graph with
as many edges as vertices are the edge sets left by deleting one edge that is not a bridge. -/
theorem spanningTrees_eq_image_erase [DecidableEq V] [DecidablePred G.IsBridge]
    (hG : G.Preconnected) (hcard : #G.edgeFinset = Fintype.card V) :
    G.spanningTrees = {e ∈ G.edgeFinset | ¬G.IsBridge e}.image G.edgeFinset.erase := by
  ext T
  simp only [mem_image, mem_filter]
  constructor
  · intro hT
    -- A spanning tree has one edge fewer than `G`.
    obtain ⟨e, heT, he⟩ := exists_eq_insert_iff.2
      ⟨(mem_spanningTrees.1 hT).1, (card_add_one_of_mem_spanningTrees hT).trans hcard.symm⟩
    have heG : e ∈ G.edgeFinset := he ▸ mem_insert_self e T
    have hTe : G.edgeFinset.erase e = T := by rw [← he, erase_insert heT]
    exact ⟨e, ⟨heG, (erase_edgeFinset_mem_spanningTrees_iff hG hcard (mem_edgeFinset.1 heG)).1
      (hTe ▸ hT)⟩, hTe⟩
  · rintro ⟨e, ⟨he, hb⟩, rfl⟩
    exact (erase_edgeFinset_mem_spanningTrees_iff hG hcard (mem_edgeFinset.1 he)).2 hb

/-- The number of spanning trees of a preconnected graph with as many edges as vertices is the
number of its edges that are not bridges. -/
theorem numSpanningTrees_eq_card_filter_not_isBridge [DecidablePred G.IsBridge]
    (hG : G.Preconnected) (hcard : #G.edgeFinset = Fintype.card V) :
    G.numSpanningTrees = #{e ∈ G.edgeFinset | ¬G.IsBridge e} := by
  classical
  rw [numSpanningTrees_def, spanningTrees_eq_image_erase hG hcard,
    card_image_of_injOn ((erase_injOn _).mono fun e he => (mem_filter.1 he).1)]

/-- **The cycle of a graph with one cycle.** In a preconnected graph with as many edges as vertices,
the edges of any cycle are all the edges that are not bridges. In particular two cycles have the
same edges. -/
theorem Walk.IsCycle.mem_edges_iff_not_isBridge {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hG : G.Preconnected) (hcard : #G.edgeFinset = Fintype.card V) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : e ∈ c.edges ↔ ¬G.IsBridge e := by
  classical
  refine ⟨fun h hb => hb.notMem_edges_of_isCycle hc h, fun hb => by_contra fun h => ?_⟩
  -- Without `e` the graph is a tree, so the cycle cannot avoid `e`.
  have hT := (mem_spanningTrees.1 ((erase_edgeFinset_mem_spanningTrees_iff hG hcard he).2 hb)).2
  rw [coe_erase, coe_edgeFinset, ← deleteEdges_fromEdgeSet, SimpleGraph.fromEdgeSet_edgeSet] at hT
  refine hT.isAcyclic _ (hc.toDeleteEdges G {e} fun f hf hfe => h ?_)
  rwa [← Set.mem_singleton_iff.1 hfe]

/-! ### Cycle graphs -/

/-- The spanning trees of the cycle graph `C_n` with `n ≥ 3` are the edge sets left by deleting one
of its edges. -/
theorem spanningTrees_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).spanningTrees =
      (cycleGraph n).edgeFinset.image (cycleGraph n).edgeFinset.erase := by
  classical
  rw [spanningTrees_eq_image_erase preconnected_cycleGraph
      ((card_edgeFinset_cycleGraph hn).trans (Fintype.card_fin n).symm),
    filter_true_of_mem fun e _ => not_isBridge_cycleGraph hn e]

/-- The cycle graph `C_n` with `n ≥ 3` has `n` spanning trees. -/
theorem numSpanningTrees_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).numSpanningTrees = n := by
  rw [numSpanningTrees_def, spanningTrees_cycleGraph hn, card_image_of_injOn (erase_injOn _),
    card_edgeFinset_cycleGraph hn]

end SimpleGraph
