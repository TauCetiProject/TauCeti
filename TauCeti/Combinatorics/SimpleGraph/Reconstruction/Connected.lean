/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Reconstruction.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Vertex.Deletion

/-!
# Hypomorphic graphs have the same connectedness

On at least three vertices, vertex-hypomorphic graphs are either both connected or both
disconnected. This follows by recognizing connectedness from the existence of two distinct
connected vertex-deleted graphs, a condition preserved by the given card isomorphisms.

For example, a graph with a universal vertex, a vertex of degree `n - 1`, is connected, so every
graph hypomorphic to it is connected when `n ≥ 3`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V}

/-- Vertex-hypomorphic graphs on at least three vertices have the same connectedness. -/
theorem IsHypomorphic.connected_iff (h : G.IsHypomorphic H) (hcard : 3 ≤ Nat.card V) :
    G.Connected ↔ H.Connected := by
  rw [G.connected_iff_exists_pair_connected_induce_compl_singleton hcard,
    H.connected_iff_exists_pair_connected_induce_compl_singleton hcard]
  have hconn (v : V) : (G.induce ({v}ᶜ : Set V)).Connected ↔
      (H.induce ({v}ᶜ : Set V)).Connected := by
    obtain ⟨e⟩ := isHypomorphic_iff.mp h v
    exact e.connected_iff
  simp_rw [hconn]

/-- On at least three vertices, every graph hypomorphic to a graph with a universal vertex, that
is a vertex adjacent to all others, is connected. -/
theorem IsHypomorphic.connected_of_isUniversal (h : G.IsHypomorphic H) (hcard : 3 ≤ Nat.card V)
    {v : V} (hv : G.IsUniversal v) : H.Connected :=
  (h.connected_iff hcard).1 (.of_isUniversal hv)

end SimpleGraph
