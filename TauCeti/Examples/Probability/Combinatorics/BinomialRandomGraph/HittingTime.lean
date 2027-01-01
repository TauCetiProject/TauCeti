/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.HittingTime
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Regression examples: the hitting time of connectivity

* On three vertices, connectivity always arrives at the time when the last isolated vertex
  disappears, for every choice of clocks.
* On four vertices this can fail. If the first two edges to arrive are `s(0, 1)` and `s(2, 3)`, then
  the second one removes the last isolated vertex without connecting the graph. So the hitting-time
  theorem is a statement about large graphs, and its probability is not `1` in general.
-/

public section

open SimpleGraph TauCeti.RandomGraph unitInterval

namespace TauCeti.Examples.HittingTime

example (U : Sym2 (Fin 3) → I) :
    arrival Connected U = arrival (fun G ↦ G.isolatedCount = 0) U := by
  have h (G : SimpleGraph (Fin 3)) : G.AtMostOneNontrivialComponent := by
    by_contra h
    obtain ⟨C, hC, hC'⟩ := exists_two_le_ncard_supp_of_not_atMostOneNontrivialComponent h
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hC'
    lia
  congr 1
  ext G
  simp [isolatedCount_eq_zero_iff, h,
    connected_iff_atMostOneNontrivialComponent_and_forall_not_isIsolated]

example {U : Sym2 (Fin 4) → I} (h₁ : U s(0, 1) < U s(2, 3))
    (h₂ : ∀ e, ¬ e.IsDiag → e ≠ s(0, 1) → e ≠ s(2, 3) → U s(2, 3) < U e) :
    arrival (fun G ↦ G.isolatedCount = 0) U < arrival Connected U := by
  have hiso : (atTime U (U s(2, 3))).isolatedCount = 0 := by
    have h01 : (atTime U (U s(2, 3))).Adj 0 1 := by simp [h₁.le]
    have h23 : (atTime U (U s(2, 3))).Adj 2 3 := by simp
    refine isolatedCount_eq_zero_iff.2 fun v ↦ ?_
    fin_cases v
    exacts [h01.not_isIsolated_left, h01.not_isIsolated_right, h23.not_isIsolated_left,
      h23.not_isIsolated_right]
  refine (arrival_le (P := fun G ↦ G.isolatedCount = 0) hiso).trans_lt (lt_of_not_ge fun h ↦ ?_)
  have hconn := (arrival_le_iff (fun _ _ h hG ↦ hG.mono h) connected_top).1 h
  -- No edge present at the time of `s(2, 3)` leaves `{0, 1}`.
  have hadj {x y : Fin 4} (hxy : (atTime U (U s(2, 3))).Adj x y) :
      s(x, y) = s(0, 1) ∨ s(x, y) = s(2, 3) := by
    rw [atTime_adj] at hxy
    by_contra hne
    have := h₂ s(x, y) (by simpa only [Sym2.mk_isDiag_iff] using hxy.2)
    grind
  simpa using (hconn.preconnected 0 2).imp_of_adj (p := fun v ↦ v = 0 ∨ v = 1)
    (fun a b hab ha ↦ by have := hadj hab; grind) (.inl rfl)

end TauCeti.Examples.HittingTime
