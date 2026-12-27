/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.Pairing
public import TauCeti.Combinatorics.MultiDigraph.VertexExpansion
import TauCeti.Combinatorics.Enumerative.PerfectMatching.Internal
import Mathlib.Tactic.Linarith

/-!
# Witnesses to failed vertex expansion in the pairing model

For expansion by `d - 1.01`, the dichotomy in
`TauCeti.PerfectMatching.lt_or_exists_subset_of_lt_card_mul_card_sub` gives two events
with exact integer thresholds. In the dense case we extract a prescribed matching
on a subset of the half-edges, ready for a union bound over prescriptions.

## References

* S. Vadhan, *Pseudorandomness*, lecture notes for CS225, Harvard University, Spring 2009,
  Chapter 4, Theorem 4.2 (the expansion target).
-/

public section

open Finset

namespace TauCeti.PerfectMatching

open MultiDigraph

variable {V P : Type*} [Fintype V] [Fintype P] [DecidableEq V] [DecidableEq P]
  (D : PerfectMatching (V × P))

/-- Failure of expansion by `d - 1.01` up to size `K` gives either many internal
pairs and boundary repeats combined or a dense set with prescribed pairs.
For a witness of size `s` the integer threshold is the first integer
strictly above `1.005 s`, even when `200 ∣ s`. In the dense case the prescription
has exactly that many pairs, in the form used by the matching completion count. -/
theorem exists_le_card_internalPairs_add_repeatCount_or_prescribed_pairs
    {K : ℝ}
    (h : ¬ (ofRotationMap D.val).IsVertexExpander K (Fintype.card P - 101 / 100)) :
    (∃ S : Finset V, S.Nonempty ∧ (#S : ℝ) ≤ K ∧
      #S + #S / 200 + 1 ≤ #(D.internalPairs S) +
        (ofRotationMap D.val).repeatCount S) ∨
    ∃ U : Finset V, U.Nonempty ∧ (#U : ℝ) ≤ K ∧
      ∃ T ∈ powersetCard (2 * (#U + #U / 200 + 1)) (U ×ˢ (univ : Finset P)),
        ∃ Q : PerfectMatching T, ∀ x : T, D.val x = Q.val x := by
  rw [isVertexExpander_iff] at h
  obtain ⟨S, hS⟩ := not_forall.mp h
  obtain ⟨hK, hfail⟩ := not_imp.mp hS
  have hn : S.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hfail
  have threshold (s b : ℕ) (hb : (1 + 1 / 200 : ℝ) * s < b) :
      s + s / 200 + 1 ≤ b := by
    have : 201 * s < 200 * b := by
      exact_mod_cast (by linarith : (201 : ℝ) * s < 200 * b)
    omega
  rcases D.lt_or_exists_subset_of_lt_card_mul_card_sub S
      (a := 1 + 1 / 200) (b := 1 / 200) (by norm_num) (by linarith) with
    hmany | ⟨U, hU, hdense⟩
  · left
    refine ⟨S, hn, hK, threshold _ _ ?_⟩
    rwa [Nat.cast_add]
  · right
    have hu : U.Nonempty := by
      by_contra he
      simp [not_nonempty_iff_eq_empty.mp he] at hdense
    have hm := Nat.mul_le_mul_left 2 (threshold _ _ hdense)
    rw [two_mul_card_internalPairs, interedges_ofRotationMap] at hm
    obtain ⟨T, ht, hc, hQ⟩ := (D.two_mul_le_card_filter_iff
      (H := U ×ˢ univ) (m := #U + #U / 200 + 1)).mp (by simpa using hm)
    exact ⟨U, hu, (Nat.cast_le.mpr (card_le_card hU)).trans hK,
      T, mem_powersetCard.mpr ⟨ht, hc⟩, hQ⟩

end TauCeti.PerfectMatching
