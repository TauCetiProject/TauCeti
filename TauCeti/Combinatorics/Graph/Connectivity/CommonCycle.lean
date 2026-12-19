/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Common cycles in vertex-connected multigraphs

Vertex connectivity of a multigraph is the vertex connectivity of its simplification. This file
therefore transfers the common-cycle characterizations of two-vertex-connectivity to multigraphs.
The cycles live in `G.toSimpleGraph`: loops and parallel edge identities do not affect vertex
connectivity, and a multigraph cycle using two parallel edges need not project to a simple cycle.

The results are the multigraph forms of the common-cycle characterizations in R. Diestel,
*Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017, Section 3.1.
-/

public section

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Two distinct actual vertices of a two-vertex-connected finite multigraph lie on a common cycle
of its simplification. -/
theorem IsVertexConnected.exists_isCycle_toSimpleGraph_mem_support [Finite V(G)]
    (hG : G.IsVertexConnected 2) {u v : V(G)} (huv : u ≠ v) :
    ∃ c : G.toSimpleGraph.Walk u u, c.IsCycle ∧ v ∈ c.support :=
  SimpleGraph.IsVertexConnected.exists_isCycle_mem_support hG huv

/-- On a finite actual vertex set with at least three vertices, two-vertex-connectivity of a
multigraph is equivalent to every pair of distinct actual vertices lying on a common cycle of its
simplification. -/
theorem isVertexConnected_two_iff_forall_exists_isCycle_toSimpleGraph_mem_support [Finite V(G)]
    (hcard : 3 ≤ Nat.card V(G)) :
    G.IsVertexConnected 2 ↔ ∀ u v, u ≠ v →
      ∃ c : G.toSimpleGraph.Walk u u, c.IsCycle ∧ v ∈ c.support :=
  SimpleGraph.isVertexConnected_two_iff_forall_exists_isCycle_mem_support hcard

/-- Every actual vertex and every edge of the simplification of a two-vertex-connected finite
multigraph lie on a common cycle of the simplification. -/
theorem IsVertexConnected.exists_isCycle_toSimpleGraph_mem_edges [Finite V(G)]
    (hG : G.IsVertexConnected 2) (x : V(G)) {e : Sym2 V(G)}
    (he : e ∈ G.toSimpleGraph.edgeSet) :
    ∃ c : G.toSimpleGraph.Walk x x, c.IsCycle ∧ e ∈ c.edges :=
  SimpleGraph.IsVertexConnected.exists_isCycle_mem_edges hG x he

/-- For a connected multigraph with at least three actual vertices, two-vertex-connectivity is
equivalent to every actual vertex and every edge of the simplification lying on a common cycle. -/
theorem isVertexConnected_two_iff_forall_exists_isCycle_toSimpleGraph_mem_edges [Finite V(G)]
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V(G)) :
    G.IsVertexConnected 2 ↔
      ∀ (x : V(G)) {e : Sym2 V(G)}, e ∈ G.toSimpleGraph.edgeSet →
        ∃ c : G.toSimpleGraph.Walk x x, c.IsCycle ∧ e ∈ c.edges := by
  exact SimpleGraph.isVertexConnected_two_iff_forall_exists_isCycle_mem_edges
    (connected_iff_toSimpleGraph_connected.mp hconn) hcard

/-- Any two edges of the simplification of a two-vertex-connected finite multigraph lie on a common
cycle of the simplification, based at either endpoint of the first edge. -/
theorem IsVertexConnected.exists_isCycle_toSimpleGraph_mem_edges_mem_edges [Finite V(G)]
    (hG : G.IsVertexConnected 2) {x : V(G)} {e f : Sym2 V(G)}
    (he : e ∈ G.toSimpleGraph.edgeSet) (hf : f ∈ G.toSimpleGraph.edgeSet) (hx : x ∈ e) :
    ∃ c : G.toSimpleGraph.Walk x x, c.IsCycle ∧ e ∈ c.edges ∧ f ∈ c.edges :=
  SimpleGraph.IsVertexConnected.exists_isCycle_mem_edges_mem_edges hG he hf hx

/-- For a connected multigraph with at least three actual vertices, two-vertex-connectivity is
equivalent to every pair of distinct edges of the simplification lying on a common cycle. -/
theorem isVertexConnected_two_iff_forall_exists_isCycle_toSimpleGraph_mem_edges_mem_edges
    [Finite V(G)]
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V(G)) :
    G.IsVertexConnected 2 ↔
      ∀ ⦃e f : Sym2 V(G)⦄, e ∈ G.toSimpleGraph.edgeSet →
        f ∈ G.toSimpleGraph.edgeSet → e ≠ f →
          ∃ (x : V(G)) (c : G.toSimpleGraph.Walk x x),
            c.IsCycle ∧ e ∈ c.edges ∧ f ∈ c.edges := by
  exact SimpleGraph.isVertexConnected_two_iff_forall_exists_isCycle_mem_edges_mem_edges
    (connected_iff_toSimpleGraph_connected.mp hconn) hcard

end Graph
