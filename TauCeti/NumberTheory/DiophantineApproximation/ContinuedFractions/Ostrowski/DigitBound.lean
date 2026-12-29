/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Ostrowski.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Bounding the cost of Ostrowski digits

For an admissible Ostrowski digit string supported through position `n`, the sum of `b k + 1`
over its nonzero digits is bounded by the sum of the first `n + 1` partial quotients.
This converts discrepancy estimates in terms of the digits of an orbit length into estimates
in terms of the continued fraction of the rotation.

A nonmaximal digit pays for its extra `1` from its own partial quotient. A maximal digit
forces the preceding digit to vanish, so the preceding partial quotient pays for the extra `1`.
The strict bound on the initial digit handles the left endpoint.

If all digits are at most `K`, for instance because all partial quotients are, the same cost
is at most `Nat.boundedQuotientConst K * log (N + 1)`, where `N` is the value of the string. This
follows from two facts: the product of `b k + 1` over the nonzero digits is at most `N + 1`, and
`Nat.boundedQuotientConst K` bounds `(m + 1) / log (m + 1)` for `1 ≤ m ≤ K`.

## References

* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, 1992,
  Theorem 3.3, pp. 26–27, second bound, and the proof of Corollary 3.5, pp. 27–28.
-/

public section

namespace TauCeti

open Finset

/-- The cost of the nonzero Ostrowski digits is at most the sum of the partial quotients
through the last allowed position. -/
theorem IsOstrowskiRep.sum_support_le_sum_partQuot {ξ : ℝ} {b : ℕ →₀ ℕ}
    (hb : IsOstrowskiRep ξ b) (hξ : Irrational ξ) {n : ℕ}
    (hs : b.support ⊆ range (n + 1)) :
    ∑ k ∈ b.support, (b k + 1) ≤ ∑ k ∈ range (n + 1), ξ.partQuot k := by
  have hprefix (m : ℕ) :
      ∑ k ∈ range m, (if b k = 0 then 0 else b k + 1) ≤
        ∑ k ∈ range m, ξ.partQuot k := by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one =>
      have hzero := hb.apply_zero_lt (hξ.not_of_terminatedAt 0)
      simp only [sum_range_one]
      split_ifs <;> omega
    | more k ih₀ ih₁ =>
      have hle := hb.apply_le_partQuot (k + 1)
      simp only [sum_range_succ (n := k + 1)]
      by_cases hmax : b (k + 1) = ξ.partQuot (k + 1)
      · have hprev := hb.apply_eq_zero_of_succ_eq (hξ.not_of_terminatedAt (k + 1)) hmax
        have hpos := ξ.one_le_partQuot (hξ.not_of_terminatedAt k)
        simp only [sum_range_succ (n := k), hprev, ite_true, add_zero]
        split_ifs <;> omega
      · split_ifs <;> omega
  have heq : ∑ k ∈ b.support, (b k + 1) =
      ∑ k ∈ range (n + 1), (if b k = 0 then 0 else b k + 1) := by
    rw [← sum_subset hs]
    · apply sum_congr rfl
      intro k hk
      simp [Finsupp.mem_support_iff.mp hk]
    · intro k _ hk
      simp [Finsupp.notMem_support_iff.mp hk]
  rw [heq]
  exact hprefix (n + 1)

/-- The product of `b k + 1` over the nonzero digits of an admissible string is at most its
value plus one. -/
theorem IsOstrowskiRep.prod_support_add_one_le {ξ : ℝ} {b : ℕ →₀ ℕ} (hb : IsOstrowskiRep ξ b) :
    ∏ k ∈ b.support, (b k + 1) ≤ Finsupp.weight ξ.convDen b + 1 := by
  obtain ⟨n, hs⟩ := exists_nat_subset_range b.support
  rw [weight_convDen_eq_sum_range hs,
    prod_subset hs fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, zero_add]]
  clear hs
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ]
    have hlt := hb.sum_range_lt n
    nlinarith [Nat.mul_le_mul_right (b n + 1) ih, Nat.mul_le_mul_left (b n) hlt]

/-- The constant `2 / log 2` for `K ≤ 3` and `(K + 1) / log (K + 1)` for larger `K`. It bounds
the ratio `(m + 1) / log (m + 1)` for `1 ≤ m ≤ K`. Hence, for Ostrowski digits that are at most `K`,
it bounds the sum of `b k + 1` over the nonzero digits divided by `log (N + 1)`, where `N ≥ 1` is
the value of the string. -/
noncomputable def _root_.Nat.boundedQuotientConst (K : ℕ) : ℝ :=
  if K ≤ 3 then 2 / Real.log 2 else (K + 1) / Real.log (K + 1)

theorem _root_.Nat.boundedQuotientConst_def (K : ℕ) :
    K.boundedQuotientConst = if K ≤ 3 then 2 / Real.log 2 else (K + 1) / Real.log (K + 1) :=
  (rfl)

@[simp]
theorem _root_.Nat.boundedQuotientConst_of_le_three {K : ℕ} (hK : K ≤ 3) :
    K.boundedQuotientConst = 2 / Real.log 2 :=
  ite_eq_left hK

@[simp]
theorem _root_.Nat.boundedQuotientConst_of_three_lt {K : ℕ} (hK : 3 < K) :
    K.boundedQuotientConst = (K + 1) / Real.log (K + 1) :=
  ite_eq_right hK.not_ge

theorem _root_.Nat.boundedQuotientConst_pos (K : ℕ) : 0 < K.boundedQuotientConst := by
  rcases le_or_gt K 3 with hK | hK
  · rw [Nat.boundedQuotientConst_of_le_three hK]
    positivity
  · rw [Nat.boundedQuotientConst_of_three_lt hK]
    have : 0 < Real.log (K + 1) := Real.log_pos (by norm_cast; omega)
    positivity

/-- The defining property of `Nat.boundedQuotientConst K`: it bounds the ratio of `m + 1` to its
logarithm for all `1 ≤ m ≤ K`. -/
theorem natCast_add_one_le_boundedQuotientConst_mul_log {K m : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) :
    (m + 1 : ℝ) ≤ K.boundedQuotientConst * Real.log (m + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_or_gt K 3 with hK | hK
  · rw [Nat.boundedQuotientConst_of_le_three hK, div_mul_eq_mul_div, le_div_iff₀ hlog2]
    have hm3 : m ≤ 3 := hmK.trans hK
    interval_cases m
    · norm_num
    · have h : Real.log (2 ^ 3) ≤ Real.log (3 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h
      norm_num at h ⊢
      exact h
    · norm_num [Real.log_four_eq]
      linarith
  · rw [Nat.boundedQuotientConst_of_three_lt hK]
    have hlogm : 0 < Real.log (m + 1) := Real.log_pos (by norm_cast; omega)
    have hlogK : 0 < Real.log (K + 1) := Real.log_pos (by norm_cast; omega)
    -- `x ↦ log x / x` is antitone on `[e, ∞)`; the point `2 < e` has the same value as `4`.
    have hanti {x : ℝ} (hx : 3 ≤ x) (hxK : x ≤ K + 1) :
        Real.log (K + 1) / (K + 1) ≤ Real.log x / x :=
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      Real.log_div_self_antitoneOn (he.trans hx) (he.trans (hx.trans hxK)) hxK
    have key : Real.log (K + 1) / (K + 1) ≤ Real.log (m + 1) / (m + 1) := by
      rcases hm.eq_or_lt with rfl | hm
      · refine (hanti (x := 4) (by norm_num) (by norm_cast; omega)).trans_eq ?_
        norm_num [Real.log_four_eq]
        ring
      · exact hanti (by norm_cast; omega) (by gcongr)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at key
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogK]
    linarith

/-- If all digits are at most `K`, the cost of the nonzero Ostrowski digits is at
most `Nat.boundedQuotientConst K` times the logarithm of the value plus one. -/
theorem IsOstrowskiRep.sum_support_le_boundedQuotientConst_mul_log {ξ : ℝ} {b : ℕ →₀ ℕ}
    (hb : IsOstrowskiRep ξ b) {K : ℕ} (hK : ∀ k, b k ≤ K) :
    ∑ k ∈ b.support, (b k + 1 : ℝ) ≤
      K.boundedQuotientConst * Real.log (Finsupp.weight ξ.convDen b + 1) := by
  calc ∑ k ∈ b.support, (b k + 1 : ℝ)
      ≤ ∑ k ∈ b.support, K.boundedQuotientConst * Real.log (b k + 1) := by
        refine sum_le_sum fun k hk ↦ natCast_add_one_le_boundedQuotientConst_mul_log ?_ (hK k)
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
    _ = K.boundedQuotientConst * Real.log (∏ k ∈ b.support, (b k + 1 : ℝ)) := by
        rw [← mul_sum, Real.log_prod fun k _ ↦ by positivity]
    _ ≤ _ := by
        have := K.boundedQuotientConst_pos.le
        gcongr
        exact_mod_cast hb.prod_support_add_one_le

end TauCeti
