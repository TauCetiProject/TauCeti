/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Recognizing connectedness from vertex deletions

A finite graph on at least three vertices is connected exactly when two distinct vertex
deletions leave connected graphs. Thus connectedness can be read from the isomorphism classes
of the vertex-deleted graphs.

The forward implication uses two leaves of a spanning tree. For the reverse implication,
the two connected induced graphs cover the vertex set and have a common vertex.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- A finite graph on at least three vertices is connected exactly when deleting either of
two distinct vertices leaves a connected graph. The cardinality bound also implies finiteness,
so no separate finiteness instance is required. -/
theorem connected_iff_exists_pair_connected_induce_compl_singleton (G : SimpleGraph V)
    (hcard : 3 ≤ Nat.card V) :
    G.Connected ↔ ∃ u v : V, u ≠ v ∧ (G.induce ({u}ᶜ : Set V)).Connected ∧
      (G.induce ({v}ᶜ : Set V)).Connected := by
  have := Nat.finite_of_card_ne_zero (by omega : Nat.card V ≠ 0)
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  classical
  constructor
  · intro hG
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    let := Fintype.ofFinite V
    obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
    exact ⟨u, v, huv,
      (hT.connected.induce_compl_singleton_of_degree_eq_one hu).mono (comap_monotone _ hTG),
      (hT.connected.induce_compl_singleton_of_degree_eq_one hv).mono (comap_monotone _ hTG)⟩
  · rintro ⟨u, v, huv, hu, hv⟩
    have hcard' : 3 ≤ ENat.card V := by simpa [ENat.card_eq_coe_natCard] using hcard
    obtain ⟨w, hwu, hwv⟩ := ENat.exists_ne_ne_of_three_le hcard' u v
    have hconn := G.induce_union_connected hu.preconnected hv.preconnected ⟨w, hwu, hwv⟩
    have hunion : ({u}ᶜ ∪ {v}ᶜ : Set V) = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      grind
    rw [hunion] at hconn
    exact G.induceUnivIso.connected_iff.mp hconn

end SimpleGraph
