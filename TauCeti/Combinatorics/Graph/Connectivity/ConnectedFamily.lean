/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Connected families of vertex sets and their quotient graphs

A finite family of pairwise disjoint connected vertex sets of a multigraph has a quotient graph,
the simple graph in which two members are adjacent when an edge joins them. It is the simple graph
obtained by contracting the members and discarding the other vertices. Loops and the multiplicity
of parallel edges play no role.

## Main definitions

* `Graph.IsConnectedFamily`: a finite set of pairwise disjoint connected vertex sets.
* `Graph.quotientGraph`: the simple graph on the members of a family.

## Main results

* `Graph.IsConnectedFamily.mono`: a connected family of a subgraph is a connected family of the
  whole multigraph.
* `Graph.quotientGraph_mono`: passing to a subgraph gives a subgraph of the quotient graph.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G H : Graph V E} {S : Finset (Set V)}

/-- A connected family of a multigraph `G` is a finite set of pairwise disjoint sets of vertices of
`G`, each inducing a connected subgraph. Its members are nonempty, since a connected multigraph has
a vertex. -/
structure IsConnectedFamily (G : Graph V E) (S : Finset (Set V)) : Prop where
  /-- Distinct members are disjoint. -/
  pairwiseDisjoint : (S : Set (Set V)).PairwiseDisjoint id
  /-- Every member consists of vertices of the multigraph. -/
  subset_vertexSet : ∀ A ∈ S, A ⊆ V(G)
  /-- Every member induces a connected subgraph. -/
  connected : ∀ A ∈ S, (G.induce A).Connected

/-- The members of a connected family are nonempty. -/
theorem IsConnectedFamily.nonempty (hS : G.IsConnectedFamily S) {A : Set V} (hA : A ∈ S) :
    A.Nonempty :=
  (hS.connected A hA).nonempty

/-- A connected family of a subgraph is a connected family of the whole multigraph. -/
theorem IsConnectedFamily.mono (hHG : H ≤ G) (hS : H.IsConnectedFamily S) :
    G.IsConnectedFamily S where
  pairwiseDisjoint := hS.pairwiseDisjoint
  subset_vertexSet A hA := (hS.subset_vertexSet A hA).trans hHG.vertexSet_mono
  connected A hA := by
    have h := connected_iff_forall_reachable.mp (hS.connected A hA)
    refine connected_iff_forall_reachable.mpr ⟨h.1, fun x y hx hy ↦ (h.2 hx hy).mono ?_⟩
    exact ⟨subset_rfl, fun e x y hxy ↦ ⟨hHG.isLink_mono hxy.1, hxy.2⟩⟩

/-- The quotient graph of a family `S` of vertex sets of `G`: the simple graph on `S` in which two
distinct members are adjacent when some edge of `G` has one end in each. -/
def quotientGraph (G : Graph V E) (S : Finset (Set V)) : SimpleGraph S :=
  SimpleGraph.fromRel fun A B ↦ ∃ x ∈ (A : Set V), ∃ y ∈ (B : Set V), G.Adj x y

@[simp]
theorem quotientGraph_adj {A B : S} : (G.quotientGraph S).Adj A B ↔
    A ≠ B ∧ ∃ x ∈ (A : Set V), ∃ y ∈ (B : Set V), G.Adj x y := by
  simp only [quotientGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ or_iff_left_of_imp ?_
  rintro ⟨x, hx, y, hy, hxy⟩
  exact ⟨y, hy, x, hx, hxy.symm⟩

/-- The quotient graph of a family in a subgraph is a subgraph of its quotient graph in the whole
multigraph. -/
theorem quotientGraph_mono (hHG : H ≤ G) (S : Finset (Set V)) :
    H.quotientGraph S ≤ G.quotientGraph S := fun A B hAB ↦ by
  obtain ⟨hne, x, hx, y, hy, e, he⟩ := quotientGraph_adj.mp hAB
  exact quotientGraph_adj.mpr ⟨hne, x, hx, y, hy, e, hHG.isLink_mono he⟩

end Graph
