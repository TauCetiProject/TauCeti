/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.AdjMatrix
public import TauCeti.Combinatorics.MultiDigraph.VertexExpansion
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Simple graphs as multidigraphs

A simple graph `G` is the symmetric multidigraph `G.toMultiDigraph` whose edges are the darts of
`G`, a dart `d` being an arc from `d.fst` to `d.snd`. Every edge of `G` thus gives two opposite
arcs and there are no loops or parallel arcs. The adjacency matrix of `G.toMultiDigraph` is the
adjacency matrix of `G` (`SimpleGraph.adjMatrix_toMultiDigraph`), both the out-degree and the
in-degree of a vertex are its degree in `G`, so that `G.toMultiDigraph` is regular of degree `d`
exactly when `G` is (`SimpleGraph.isRegularOfDegree_toMultiDigraph_iff`), and the
out-neighbourhood of a set of vertices is the union of their neighbourhoods in `G`
(`SimpleGraph.outNeighborFinset_toMultiDigraph`).
-/

public section

open Finset TauCeti

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The symmetric multidigraph of a simple graph, with one arc from `d.fst` to `d.snd` for each
dart `d`. -/
def toMultiDigraph : MultiDigraph V G.Dart where
  src d := d.fst
  tgt d := d.snd

@[simp]
theorem toMultiDigraph_src (d : G.Dart) : G.toMultiDigraph.src d = d.fst := (rfl)

@[simp]
theorem toMultiDigraph_tgt (d : G.Dart) : G.toMultiDigraph.tgt d = d.snd := (rfl)

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

/-- The out-degree of a vertex in `G.toMultiDigraph` is its degree in `G`. -/
@[simp]
theorem outDegree_toMultiDigraph (v : V) : G.toMultiDigraph.outDegree v = G.degree v := by
  rw [← MultiDigraph.card_outEdges, ← dart_fst_fiber_card_eq_degree]
  congr 1
  ext d
  simp

/-- The in-degree of a vertex in `G.toMultiDigraph` is its degree in `G`: reversing darts matches
the darts ending at `v` with those starting at `v`. -/
@[simp]
theorem inDegree_toMultiDigraph (v : V) : G.toMultiDigraph.inDegree v = G.degree v := by
  rw [← MultiDigraph.card_inEdges, ← dart_fst_fiber_card_eq_degree]
  refine card_nbij' Dart.symm Dart.symm ?_ ?_ ?_ ?_ <;> intro d <;> simp

/-- The adjacency matrix of `G.toMultiDigraph` is the adjacency matrix of `G`. -/
@[simp]
theorem adjMatrix_toMultiDigraph (R : Type*) [AddMonoidWithOne R] :
    G.toMultiDigraph.adjMatrix R = G.adjMatrix R := by
  refine Matrix.ext fun u v ↦ ?_
  rw [MultiDigraph.adjMatrix_apply, adjMatrix_apply]
  split_ifs with h
  · rw [card_eq_one.2 ⟨⟨(u, v), h⟩, ?_⟩, Nat.cast_one]
    ext d
    simp [Dart.ext_iff, Prod.ext_iff]
  · rw [card_eq_zero.2 ?_, Nat.cast_zero]
    refine eq_empty_of_forall_notMem fun d hd ↦ h ?_
    obtain ⟨rfl, rfl⟩ := (mem_filter.1 hd).2
    exact d.adj

/-- `G.toMultiDigraph` is regular of degree `d` exactly when `G` is. -/
@[simp]
theorem isRegularOfDegree_toMultiDigraph_iff {d : ℕ} :
    G.toMultiDigraph.IsRegularOfDegree d ↔ G.IsRegularOfDegree d := by
  simp [MultiDigraph.isRegularOfDegree_iff, IsRegularOfDegree]

/-- The out-neighbourhood of a set `S` of vertices in `G.toMultiDigraph` is the union of the
neighbourhoods in `G` of the vertices of `S`. -/
theorem outNeighborFinset_toMultiDigraph (S : Finset V) :
    G.toMultiDigraph.outNeighborFinset S = S.biUnion fun v ↦ G.neighborFinset v := by
  ext w
  simp only [MultiDigraph.mem_outNeighborFinset, toMultiDigraph_src, toMultiDigraph_tgt,
    mem_biUnion, mem_neighborFinset]
  exact ⟨fun ⟨d, hd, hw⟩ ↦ ⟨_, hd, hw ▸ d.adj⟩, fun ⟨v, hv, h⟩ ↦ ⟨⟨(v, w), h⟩, hv, rfl⟩⟩

/-- The complete graph on `n` vertices is a `(1, n - 1)` vertex expander: a single vertex has the
other `n - 1` vertices as out-neighbours. -/
theorem isVertexExpander_top_toMultiDigraph :
    (⊤ : SimpleGraph V).toMultiDigraph.IsVertexExpander 1 (Fintype.card V - 1) := by
  refine TauCeti.MultiDigraph.isVertexExpander_one_iff.2 fun v ↦ ?_
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  rw [outNeighborFinset_toMultiDigraph, Finset.singleton_biUnion, neighborFinset_top,
    Finset.card_compl, Finset.card_singleton, Nat.cast_sub hV]
  simp

end SimpleGraph
