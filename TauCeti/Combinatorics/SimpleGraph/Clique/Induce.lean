/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Clique numbers on sets of vertices

Splitting a clique across two sets gives an upper bound on the clique number of their union.
In a finite graph, a clique complete to a set gives a lower bound on the ambient clique number.
These bounds let one count cliques before and after replacing a set by a weighted vertex.
-/

public section

namespace SimpleGraph

open scoped Finset

variable {V : Type*} {G : SimpleGraph V} {s t : Set V} {K : Finset V}

/-- A clique contained in a finite set has at most the clique number of the induced graph. -/
theorem IsClique.card_le_cliqueNum_induce [Finite s] (hK : G.IsClique K) (hs : ↑K ⊆ s) :
    #K ≤ (G.induce s).cliqueNum := by
  classical
  have h : (G.induce s).IsNClique #K (K.subtype (· ∈ s)) := by
    rw [isNClique_induce_iff, Finset.subtype_map, Finset.filter_eq_self.mpr hs]
    exact ⟨hK, rfl⟩
  exact h.card_eq ▸ h.isClique.card_le_cliqueNum

/-- The clique number is subadditive on unions of vertex sets. -/
theorem cliqueNum_induce_union_le (G : SimpleGraph V) (s t : Set V) :
    (G.induce (s ∪ t)).cliqueNum ≤ (G.induce s).cliqueNum + (G.induce t).cliqueNum := by
  classical
  by_cases hb : BddAbove {n | ∃ L, (G.induce (s ∪ t)).IsNClique n L}
  swap
  · rw [cliqueNum, Nat.sSup_of_not_bddAbove hb]
    exact Nat.zero_le _
  have liftClique {u : Set V} {n : ℕ} {L : Finset V} (hL : G.IsNClique n L) (hu : ↑L ⊆ u) :
      ∃ M, (G.induce u).IsNClique n M := by
    refine ⟨L.subtype (· ∈ u), ?_⟩
    rwa [isNClique_induce_iff, Finset.subtype_map_of_mem fun x hx ↦ hu hx]
  have bound {u : Set V} (hu : u ⊆ s ∪ t) {L : Finset V} (hL : G.IsClique L) (hs : ↑L ⊆ u) :
      #L ≤ (G.induce u).cliqueNum := by
    refine le_csSup (hb.mono ?_) (liftClique ⟨hL, rfl⟩ hs)
    rintro n ⟨M, hM⟩
    rw [isNClique_induce_iff] at hM
    exact liftClique hM (M.map_subtype_subset.trans hu)
  obtain ⟨K, hK⟩ := (G.induce (s ∪ t)).exists_isNClique_cliqueNum
  rw [isNClique_induce_iff] at hK
  have hsub := K.map_subtype_subset
  rw [← hK.card_eq, ← Finset.card_filter_add_card_filter_not (· ∈ s)]
  apply Nat.add_le_add
  · exact bound Set.subset_union_left (hK.isClique.subset (Finset.filter_subset _ _))
      fun _ hv ↦ (Finset.mem_filter.mp hv).2
  · apply bound Set.subset_union_right (hK.isClique.subset (Finset.filter_subset _ _))
    intro v hv
    obtain ⟨h, hn⟩ := Finset.mem_filter.mp hv
    exact (hsub h).resolve_left hn

/-- If a clique is complete to a set, its size plus the clique number on that set is at most
the ambient clique number. -/
theorem IsClique.card_add_cliqueNum_induce_le [Finite V] (hK : G.IsClique K)
    (h : G.IsCompleteBetween K s) : #K + (G.induce s).cliqueNum ≤ G.cliqueNum := by
  classical
  obtain ⟨L, hL⟩ := (G.induce s).exists_isNClique_cliqueNum
  rw [isNClique_induce_iff] at hL
  have hd := h.disjoint.mono_right L.map_subtype_subset
  rw [← hL.card_eq, ← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hd)]
  apply IsClique.card_le_cliqueNum
  have := G.symm
  rw [Finset.coe_union, isClique_iff, Set.pairwise_union_of_symm]
  exact ⟨hK, hL.isClique, fun _ hu _ hv _ ↦ h hu (L.map_subtype_subset hv)⟩

/-- Maximum cliques in two sets complete to each other combine to give a clique in any
finite induced subgraph containing both sets. -/
theorem IsCompleteBetween.cliqueNum_induce_add_le {u : Set V} [Finite u]
    (h : G.IsCompleteBetween s t) (hs : s ⊆ u) (ht : t ⊆ u) :
    (G.induce s).cliqueNum + (G.induce t).cliqueNum ≤ (G.induce u).cliqueNum := by
  rw [cliqueNum_congr (G.induceHomOfLE hs).isoInduceRange,
    cliqueNum_congr (G.induceHomOfLE ht).isoInduceRange]
  obtain ⟨K, hK⟩ :=
    ((G.induce u).induce (Set.range (G.induceHomOfLE hs))).exists_isNClique_cliqueNum
  rw [isNClique_induce_iff] at hK
  rw [← hK.card_eq]
  apply hK.isClique.card_add_cliqueNum_induce_le
  rintro x hx _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ := K.map_subtype_subset hx
  simpa only [induceHomOfLE_apply, induce_adj, Set.coe_inclusion] using h z.property y.property

end SimpleGraph
