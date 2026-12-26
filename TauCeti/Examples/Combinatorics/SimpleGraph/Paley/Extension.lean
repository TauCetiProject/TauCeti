/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Digraph.Tournament.Paley
import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty.Witness
import TauCeti.Combinatorics.SimpleGraph.Paley.Extension
import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic

/-!
# Extension in small Paley graphs and tournaments

The two-sign error bound gives extension on two vertices in the graph of order nine and
the tournament of order seven, even though the general threshold asks for order above sixteen.
The graph of order five and the tournament of order three show that some size restriction
is necessary. Overlapping requests can fail even when the order is large enough.
-/

open Finset SimpleGraph

namespace TauCeti.PaleyExample

-- The nine-vertex rook's graph realizes all patterns on at most two vertices.
example : (paleyGraph F9).HasExtensionPropertyUpTo 2 := by
  have hq := Nat.card_eq_fintype_card.trans card_F9
  apply hasExtensionPropertyUpTo_paleyGraph (by rw [hq])
  exact quadraticPatternError_two_lt (by rw [hq]; decide)

-- In the pentagon, 0 and 1 have no common neighbour.
example : ¬(paleyGraph (ZMod 5)).HasExtensionPropertyUpTo 2 := by
  intro h
  obtain ⟨x, hx⟩ := (hasExtensionPropertyUpTo_iff_exists_isExtensionWitness _).mp h
    {0, 1} ∅ (by simp) (by decide)
  have hnone : ¬∃ z, (paleyGraph (ZMod 5)).Adj z 0 ∧ (paleyGraph (ZMod 5)).Adj z 1 := by
    simp only [paleyGraph_adj]
    decide
  exact hnone ⟨x, hx.adj (by simp), hx.adj (by simp)⟩

-- Every three-vertex graph occurs as an induced subgraph at order seventeen.
example (H : SimpleGraph (Fin 3)) : Nonempty (H ↪g paleyGraph (ZMod 17)) :=
  nonempty_embedding_paleyGraph (n := 2) (by simp) (by norm_num) H (by simp)

-- Even at this order, no vertex can witness the request A = B = {0}.
example : ¬∃ z, (paleyGraph (ZMod 17)).IsExtensionWitness {0} {0} z := by
  rintro ⟨z, hz⟩
  simpa using hz.disjoint

-- Without the congruence condition the graph can be complete already at order seven.
example : ¬(paleyGraph (ZMod 7)).HasExtensionPropertyUpTo 1 := by
  rw [paleyGraph_eq_top (by decide)]
  intro h
  obtain ⟨z, hz⟩ := (hasExtensionPropertyUpTo_iff_exists_isExtensionWitness _).mp h
    ∅ {0} (by simp) (by simp)
  apply hz.not_adj (mem_singleton_self 0)
  simpa using hz.notMem_right

-- In the tournament of order seven we may choose an arc direction for each of two vertices.
example {A B : Finset (ZMod 7)} (hAB : Disjoint A B) (hcard : #A + #B ≤ 2) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament (ZMod 7)).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament (ZMod 7)).Adj b z :=
  paleyTournament_exists_adj_forall (quadraticPatternError_two_lt (by simp)) hAB hcard

-- Putting 0 in both sets would require opposite arcs.
example : ¬∃ z, (paleyTournament (ZMod 7)).Adj z 0 ∧ (paleyTournament (ZMod 7)).Adj 0 z := by
  have h : (paleyTournament (ZMod 7)).IsTournament := by simp
  rintro ⟨z, hz, hz'⟩
  exact h.asymm z 0 hz hz'

-- In the directed triangle every one-vertex request works.
example {A B : Finset (ZMod 3)} (hcard : #A + #B ≤ 1) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament (ZMod 3)).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament (ZMod 3)).Adj b z := by
  refine paleyTournament_exists_adj_forall_of_card_le (by norm_num) ?_ hcard
  rw [Finset.disjoint_left]
  intro x ha hb
  linarith [card_pos.mpr ⟨x, ha⟩, card_pos.mpr ⟨x, hb⟩]

-- No vertex of that triangle sends arcs to both 0 and 1.
example : ¬∃ z, (paleyTournament (ZMod 3)).Adj z 0 ∧ (paleyTournament (ZMod 3)).Adj z 1 := by
  simp only [paleyTournament_adj]
  decide

end TauCeti.PaleyExample
