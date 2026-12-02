/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős's lower bound for Ramsey numbers

Erdős's counting argument bounds Ramsey numbers from below. With `r` colours there are
`r ^ (n.choose 2)` colourings of the edges of the complete graph on `n` vertices, and for a fixed
set of `k` vertices and a fixed colour, a proportion `r ^ (-(k.choose 2))` of them make that set
monochromatic in that colour. By the union bound over the `n.choose k` sets of `k` vertices and the
`r` colours, if `n.choose k * r < r ^ (k.choose 2)`, some colouring has no monochromatic set of `k`
vertices, so `n` is less than the Ramsey number of `k` in each colour. The count of colourings for
one set and one colour is `SimpleGraph.card_isClique_labelGraph_mul_pow`.

For two colours, choosing `n` as the integer square root of `2 ^ k` gives Erdős's exponential lower
bound `R(k, k) > 2 ^ (k / 2)` for every `k ≥ 3`, written without real exponents as
`2 ^ k < R(k, k) ^ 2`.

## Main results

* `TauCeti.lt_ramseyNumber_const_of_choose_mul_card_lt`: the counting criterion for any finite
  nonempty type of colours and equal demands.
* `TauCeti.lt_ramseyNumber_of_choose_mul_two_lt`: its two-colour case,
  `n.choose k * 2 < 2 ^ k.choose 2 → n < R(k, k)`.
* `TauCeti.two_pow_lt_ramseyNumber_sq`: Erdős's lower bound `2 ^ k < R(k, k) ^ 2` for `k ≥ 3`.

## References

* P. Erdős, *Some remarks on the theory of graphs*, Bulletin of the American Mathematical Society
  53 (1947), 292–294: Theorem 1 and inequality (1) in its proof.
* R. Diestel, *Graph Theory*, Lemma 11.1.2 and Theorem 11.1.3.
* S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, Dynamic Survey
  DS1, §2.4, item (1).
-/

public section

open Finset SimpleGraph Nat

namespace TauCeti

/-- **Erdős's counting criterion** for equal demands: if `n.choose k * r < r ^ k.choose 2` for the
number `r` of colours, then some colouring of the edges of the complete graph on `n` vertices with
`r` colours has no set of `k` vertices all of whose edges have one colour, so `n` is less than the
Ramsey number with demand `k` in every colour. -/
theorem lt_ramseyNumber_const_of_choose_mul_card_lt {K : Type*} [Fintype K] [Nonempty K]
    {n k : ℕ} (h : n.choose k * Fintype.card K < Fintype.card K ^ k.choose 2) :
    n < ramseyNumber (fun _ : K ↦ k) := by
  classical
  -- The colourings with a monochromatic set of `k` vertices.
  let bad : Finset (TopEdgeLabeling (Fin n) K) :=
    (powersetCard k univ).biUnion fun s : Finset (Fin n) ↦ univ.biUnion fun c ↦
      {C : TopEdgeLabeling (Fin n) K | (C.labelGraph c).IsClique (s : Set (Fin n))}
  have hbad : #bad * Fintype.card K ^ k.choose 2 ≤
      n.choose k * Fintype.card K * Fintype.card K ^ n.choose 2 := by
    calc #bad * Fintype.card K ^ k.choose 2
        ≤ (∑ s ∈ powersetCard k (univ : Finset (Fin n)), ∑ c : K,
            #{C : TopEdgeLabeling (Fin n) K | (C.labelGraph c).IsClique (s : Set (Fin n))}) *
            Fintype.card K ^ k.choose 2 :=
          Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
      _ = ∑ _ ∈ powersetCard k (univ : Finset (Fin n)), ∑ _ : K, Fintype.card K ^ n.choose 2 := by
          rw [sum_mul]
          refine sum_congr rfl fun s hs ↦ ?_
          rw [sum_mul]
          refine sum_congr rfl fun c _ ↦ ?_
          have := card_isClique_labelGraph_mul_pow s c
          rwa [(mem_powersetCard.1 hs).2, Fintype.card_fin] at this
      _ = n.choose k * Fintype.card K * Fintype.card K ^ n.choose 2 := by
          simp [mul_assoc]
  have hlt : #bad < #(univ : Finset (TopEdgeLabeling (Fin n) K)) := by
    rw [Finset.card_univ, card_topEdgeLabeling, Fintype.card_fin]
    refine Nat.lt_of_mul_lt_mul_right (a := Fintype.card K ^ k.choose 2) (hbad.trans_lt ?_)
    rw [mul_comm (Fintype.card K ^ n.choose 2)]
    exact Nat.mul_lt_mul_of_pos_right h (pow_pos Fintype.card_pos _)
  obtain ⟨C, -, hC⟩ := exists_mem_notMem_of_card_lt_card hlt
  by_contra hn
  obtain ⟨c, s, hs⟩ := ramseyProp_iff.1 (ramseyProp_iff_ramseyNumber_le.2 (not_lt.1 hn)) C
  exact hC (mem_biUnion.2 ⟨s, mem_powersetCard.2 ⟨subset_univ _, hs.card_eq⟩,
    mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨mem_univ _, hs.isClique⟩⟩⟩)

/-- **Erdős's counting criterion** for two colours: if `n.choose k * 2 < 2 ^ k.choose 2`, then
`n < R(k, k)`. -/
theorem lt_ramseyNumber_of_choose_mul_two_lt {n k : ℕ} (h : n.choose k * 2 < 2 ^ k.choose 2) :
    n < ramseyNumber ![k, k] := by
  rw [Matrix.vec_single_eq_const, Matrix.vecCons_const]
  exact lt_ramseyNumber_const_of_choose_mul_card_lt (by simpa using h)

/-- **Erdős's lower bound** for diagonal two-colour Ramsey numbers: `2 ^ k < R(k, k) ^ 2` for every
`k ≥ 3`, that is, `R(k, k) > 2 ^ (k / 2)` with a real exponent. -/
theorem two_pow_lt_ramseyNumber_sq {k : ℕ} (hk : 3 ≤ k) : 2 ^ k < ramseyNumber ![k, k] ^ 2 := by
  -- The criterion applies to the integer square root `n` of `2 ^ k`.
  set n := Nat.sqrt (2 ^ k)
  have hfac : 2 ^ (k + 2) < (k !) ^ 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hj : 3 ! * (3 + 1) ^ j ≤ (3 + j)! := factorial_mul_pow_le_factorial
    calc 2 ^ (j + 3 + 2) = 32 * 2 ^ j := by ring
      _ < 36 * 2 ^ j := by have := Nat.one_le_two_pow (n := j); omega
      _ ≤ 36 * 16 ^ j := by gcongr; norm_num
      _ = (3 ! * (3 + 1) ^ j) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
        norm_num [factorial]
      _ ≤ ((j + 3)!) ^ 2 := by rw [add_comm j 3]; gcongr
  have hchoose : 2 * k.choose 2 + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := add_one_mul_choose_eq j 1
    rw [choose_one_right] at this
    linarith
  have hcrit : n.choose k * 2 < 2 ^ k.choose 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_right (a := (k !) ^ 2) ?_)
    calc (n.choose k * 2) ^ 2 * (k !) ^ 2 = 4 * (n.descFactorial k) ^ 2 := by
          rw [descFactorial_eq_factorial_mul_choose]
          ring
      _ ≤ 4 * (n ^ 2) ^ k := by
          rw [← pow_mul, mul_comm 2 k, pow_mul]
          gcongr
          exact descFactorial_le_pow n k
      _ ≤ 4 * (2 ^ k) ^ k := by gcongr 4 * ?_ ^ k; exact Nat.sqrt_le' _
      _ = 2 ^ (2 * k.choose 2) * 2 ^ (k + 2) := by
          rw [← pow_add, ← pow_mul, show 2 * k.choose 2 + (k + 2) = k * k + 2 by omega, pow_add]
          ring
      _ < 2 ^ (2 * k.choose 2) * (k !) ^ 2 := by gcongr
      _ = (2 ^ k.choose 2) ^ 2 * (k !) ^ 2 := by rw [← pow_mul, mul_comm (k.choose 2)]
  calc 2 ^ k < (n + 1) ^ 2 := Nat.lt_succ_sqrt' _
    _ ≤ ramseyNumber ![k, k] ^ 2 := by gcongr; exact lt_ramseyNumber_of_choose_mul_two_lt hcrit

end TauCeti
