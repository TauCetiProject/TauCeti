/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PrescribedCycle

/-!
# Cycles through prescribed vertices of a multigraph

This file gives Dirac's prescribed-vertex cycle theorem for multigraphs. Since vertex connectivity
ignores loops and parallel edges, the common cycle is a cycle of the simplification and contains
the prescribed actual vertices.

See G. A. Dirac, *In abstrakten Graphen vorhandene vollständige 4-Graphen und ihre
Unterteilungen*, Math. Nachr. 22 (1960), 61–85.
-/

public section

open Finset

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Dirac's theorem for multigraphs.** For `2 ≤ k`, every set of at most `k` actual vertices
of a `k`-vertex-connected multigraph with finitely many actual vertices lies on a common cycle of
the simplification. -/
theorem IsVertexConnected.exists_isCycle_toSimpleGraph_forall_mem_support [Finite V(G)] {k : ℕ}
    (hk : 2 ≤ k) (h : G.IsVertexConnected k) {S : Finset V(G)} (hS : #S ≤ k) :
    ∃ (u : V(G)) (c : G.toSimpleGraph.Walk u u), c.IsCycle ∧ ∀ x ∈ S, x ∈ c.support :=
  SimpleGraph.IsVertexConnected.exists_isCycle_forall_mem_support hk h hS

end Graph
