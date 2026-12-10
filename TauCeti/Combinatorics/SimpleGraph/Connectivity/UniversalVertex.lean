/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Connectivity in the presence of a universal vertex

Adjoining a universal vertex to a nonempty graph raises vertex connectivity by one. In threshold
form, a graph with universal vertex `x` is `(k + 1)`-vertex-connected if and only if deleting
`x` leaves a `k`-vertex-connected graph. The statement includes infinite graphs and thresholds.

This is the connectivity ingredient in passing from sufficient conditions for Hamilton cycles
to sufficient conditions for Hamilton paths by adjoining a universal vertex; see Diestel,
*Graph Theory*, Section 10.1.
-/

public section

namespace SimpleGraph

open Set.Notation

variable {V : Type*} {G : SimpleGraph V} {x : V} {k : ℕ∞}

/-- A graph with a universal vertex is `(k + 1)`-vertex-connected exactly when deleting that
vertex leaves a `k`-vertex-connected graph. No finiteness assumption is required. -/
theorem IsUniversal.isVertexConnected_iff (hx : G.IsUniversal x) :
    G.IsVertexConnected (k + 1) ↔ (G.induce {x}ᶜ).IsVertexConnected k := by
  constructor
  · intro h
    exact IsVertexConnected.induce_compl (Set.finite_singleton x) (by simpa [add_comm] using h)
  · intro h
    refine SimpleGraph.isVertexConnected_iff.2 ⟨?_, fun s hs a b ↦ ?_⟩
    · have hcard := h.add_one_le_card
      rw [ENat.card_coe_set_eq] at hcard
      rw [← Set.encard_add_encard_compl ({x} : Set V), Set.encard_singleton]
      grw [← hcard]
      simp [add_comm, add_left_comm]
    · by_cases hxs : x ∈ s
      · have heq : Subtype.val '' ({x}ᶜ ↓∩ s) = s \ {x} := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
          aesop
        have ht : ({x}ᶜ ↓∩ s).encard < k := by
          have hc := Set.encard_sdiff_singleton_add_one hxs
          rw [← heq, Subtype.val_injective.encard_image] at hc
          rw [← hc] at hs
          exact (ENat.add_lt_add_iff_right (by simp)).1 hs
        have ha : a.val ≠ x := fun he ↦ a.property (he ▸ hxs)
        have hb : b.val ≠ x := fun he ↦ b.property (he ▸ hxs)
        have hr := isVertexReachable_def.1 (h.isVertexReachable ⟨a, ha⟩ ⟨b, hb⟩) ht
          (by exact a.property) (by exact b.property)
        exact hr.map (induceHom (Embedding.induce {x}ᶜ).toHom fun _ hy ↦ by simpa using hy)
      · have key (a : ↥sᶜ) : (G.induce sᶜ).Reachable a ⟨x, hxs⟩ := by
          by_cases ha : a.val = x
          · exact ha ▸ Reachable.rfl
          · exact Adj.reachable (induce_adj.2 (hx (Ne.symm ha)).symm)
        exact (key a).trans (key b).symm

/-- The vertex connectivity of a graph with a universal vertex is one more than that of the
vertex-deleted graph, provided at least one other vertex exists. -/
theorem IsUniversal.vertexConnectivity_eq [Nontrivial V] (hx : G.IsUniversal x) :
    G.vertexConnectivity = (G.induce {x}ᶜ).vertexConnectivity + 1 := by
  have : Nonempty ({x}ᶜ : Set V) := by
    obtain ⟨y, hy⟩ := exists_ne x
    exact ⟨y, hy⟩
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  cases n with
  | zero => simp
  | succ n =>
      rw [← isVertexConnected_iff_le_vertexConnectivity, Nat.cast_succ,
        ENat.add_le_add_iff_right (by simp), ← isVertexConnected_iff_le_vertexConnectivity]
      simpa only [Nat.cast_succ] using hx.isVertexConnected_iff (k := (n : ℕ∞))

end SimpleGraph
