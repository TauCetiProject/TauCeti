/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Clique numbers on sets of vertices

Splitting a clique across two sets gives an upper bound on the clique number of their union.
Conversely, a clique complete to a set can be enlarged by a maximum clique in that set.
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

/-- The clique number on a union of finite sets is subadditive. -/
theorem cliqueNum_induce_union_le (G : SimpleGraph V) (s t : Set V) [Finite s] [Finite t] :
    (G.induce (s ∪ t)).cliqueNum ≤ (G.induce s).cliqueNum + (G.induce t).cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := (G.induce (s ∪ t)).exists_isNClique_cliqueNum
  rw [isNClique_induce_iff] at hK
  have hsub := K.map_subtype_subset
  rw [← hK.card_eq, ← Finset.card_filter_add_card_filter_not (· ∈ s)]
  apply Nat.add_le_add
  · exact (hK.isClique.subset (Finset.filter_subset _ _)).card_le_cliqueNum_induce
      fun _ hv ↦ (Finset.mem_filter.mp hv).2
  · apply (hK.isClique.subset (Finset.filter_subset _ _)).card_le_cliqueNum_induce
    intro v hv
    obtain ⟨h, hn⟩ := Finset.mem_filter.mp hv
    exact (hsub h).resolve_left hn

/-- A clique complete to a set extends by the clique number on that set. -/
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

end SimpleGraph
