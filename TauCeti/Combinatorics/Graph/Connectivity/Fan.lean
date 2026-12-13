/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan

/-!
# Fans in vertex-connected multigraphs

This file gives the fan lemma for a multigraph in terms of paths in its simplification. This is the
natural vertex-connectivity statement: loops and parallel edge identities do not affect the
existence or vertex-disjointness of the paths.

See R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
Corollary 3.3.4.
-/

public section

open Finset

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β} {x : V(G)} {U : Finset V(G)}

/-- **The fan lemma for multigraphs.** In a `k`-vertex-connected multigraph with finitely many
actual vertices, an actual vertex `x` outside a set `U` of at least `k` actual vertices is joined to
`U` in the simplification by `k` paths that pairwise meet only at `x`. Each path has no vertex of
`U` other than its endpoint. -/
theorem IsVertexConnected.exists_fan_toSimpleGraph [Finite V(G)] {k : ℕ}
    (h : G.IsVertexConnected k)
    (hx : x ∉ U) (hU : k ≤ #U) :
    ∃ (u : Fin k → V(G)) (P : ∀ i, G.toSimpleGraph.Walk x (u i)), Function.Injective u ∧
      (∀ i, u i ∈ U) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ y ∈ (P i).support, y ≠ u i → y ∉ U) ∧
      Pairwise fun i j ↦ ∀ y ∈ (P i).support, y ∈ (P j).support → y = x :=
  SimpleGraph.IsVertexConnected.exists_fan h hx hU

end Graph
