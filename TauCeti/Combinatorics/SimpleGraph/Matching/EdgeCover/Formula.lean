/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.EdgeCover.Basic
public import TauCeti.Combinatorics.SimpleGraph.Matching.TutteBerge

/-!
# The edge cover formula

In a finite graph without isolated vertices, twice the minimum size of an edge cover is the
maximum of `|W| + o(G[W])` over vertex sets `W`, where `o` counts components of odd order.
The maximizing sets are precisely the complements of the sets attaining the Tutte–Berge
formula. Thus a certificate for the matching number also certifies the edge cover number.

The proof combines `SimpleGraph.matchingNum_add_edgeCoverNum` (Gallai's identity) with
`SimpleGraph.exists_two_mul_matchingNum_add_numOddComponents_eq` (Tutte–Berge), following
A. Schrijver, *A Course in Combinatorial Optimization* (2017), Corollary 5.1b, p. 79.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

-- Add twice the matching number to the edge cover bound. By Gallai's identity the
-- right side becomes the right side of the Tutte–Berge bound for Wᶜ, plus |W|.
private theorem two_mul_matchingNum_add_two_mul_edgeCoverNum
    (h : ∀ v, ∃ w, G.Adj v w) (W : Set V) :
    2 * G.matchingNum + 2 * G.edgeCoverNum = W.encard + (ENat.card V + Wᶜ.encard) := by
  rw [← mul_add, matchingNum_add_edgeCoverNum h, add_left_comm W.encard,
    encard_add_encard_compl, two_mul]

/-- Every vertex set `W` gives a lower bound on twice the edge cover number, namely the
size of `W` plus the number of odd components of the graph induced on `W`. -/
theorem encard_add_encard_oddComponents_induce_le_two_mul_edgeCoverNum (W : Set V) :
    W.encard + (G.induce W).oddComponents.encard ≤ 2 * G.edgeCoverNum := by
  by_cases h : G.edgeCoverNum = ⊤
  · simp [h]
  rw [edgeCoverNum_eq_top_iff] at h
  push Not at h
  obtain ⟨hadj, hfin⟩ := h
  have hle := G.two_mul_matchingNum_add_numOddComponents_le Wᶜ
  rw [numOddComponents_compl, (toFinite _).cast_ncard_eq] at hle
  apply (ENat.add_le_add_iff_left (k := 2 * G.matchingNum) (by simp [two_mul])).mp
  rw [two_mul_matchingNum_add_two_mul_edgeCoverNum hadj, add_left_comm]
  exact add_le_add_right hle _

/-- A set attains the edge cover bound exactly when its complement attains the
Tutte–Berge bound. -/
theorem encard_add_encard_oddComponents_induce_eq_two_mul_edgeCoverNum_iff [Finite V]
    (h : ∀ v, ∃ w, G.Adj v w) (W : Set V) :
    W.encard + (G.induce W).oddComponents.encard = 2 * G.edgeCoverNum ↔
      2 * G.matchingNum + G.numOddComponents Wᶜ = ENat.card V + Wᶜ.encard := by
  have hc : AddLECancellable (2 * G.matchingNum) := by simp [two_mul]
  rw [← hc.inj_right, two_mul_matchingNum_add_two_mul_edgeCoverNum h, add_left_comm,
    (ENat.addLECancellable_of_lt_top (toFinite W).encard_lt_top).inj_right]
  rw [numOddComponents_compl, (toFinite _).cast_ncard_eq]

/-- **The edge cover formula.** If every vertex has a neighbour, twice the edge cover
number is the largest value of `|W| + o(G[W])`. On an infinite vertex type the whole
vertex set attains `⊤`. -/
theorem isGreatest_encard_add_encard_oddComponents_induce (h : ∀ v, ∃ w, G.Adj v w) :
    IsGreatest (range fun W : Set V ↦ W.encard + (G.induce W).oddComponents.encard)
      (2 * G.edgeCoverNum) := by
  refine ⟨?_, ?_⟩
  · cases finite_or_infinite V
    · obtain ⟨U, hU⟩ := G.exists_two_mul_matchingNum_add_numOddComponents_eq
      refine ⟨Uᶜ, (encard_add_encard_oddComponents_induce_eq_two_mul_edgeCoverNum_iff h _).2 ?_⟩
      rwa [compl_compl]
    · exact ⟨univ, by simp [ENat.card_eq_top_of_infinite]⟩
  · rintro _ ⟨W, rfl⟩
    exact encard_add_encard_oddComponents_induce_le_two_mul_edgeCoverNum W

end SimpleGraph
