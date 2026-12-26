/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Probability.OptimalStopping.Odds.Threshold
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Algebra.Order.Field.OneAddInvPow
import TauCeti.Analysis.MeanInequalities.ProdOneAdd
import TauCeti.Analysis.SpecialFunctions.Exp.OneAddInvPow

/-!
# The sharp lower bound for the value of the odds problem

By Bruss's odds theorem, the largest probability of stopping on the last success among independent
trials `0, …, n - 1` with success probabilities `p j` is `oneSuccessProb p s n`, where
`s = oddsThreshold p n` (`TauCeti.isGreatest_integral_stoppedValue_lastSuccessReward`). This file
bounds that value from below, uniformly in the `p j`.

Suppose that no success at all is at most as likely as exactly one success. When every `p j < 1`
this says that the odds `p j / (1 - p j)` sum to at least `1`
(`TauCeti.prod_le_oneSuccessProb_iff_one_le_sum_div`). Then the value is at least
`(n / (n + 1)) ^ n`, and it exceeds `1 / e` for every `n`. Both bounds are sharp: `n` trials of
success probability `1 / (n + 1)` have value exactly `(n / (n + 1)) ^ n`, and these numbers tend
to `1 / e`, which is therefore the greatest lower bound of the values over all numbers of trials.

The bound comes from a single use of the arithmetic–geometric mean inequality. Let `x` be the sum
of the odds `r j = p j / (1 - p j)` of the trials after `s`; it is less than `1`, since `s` is the
threshold. The condition at `s` shows that the reciprocal of the value is at most
`(1 + (1 - x)) * ∏ (1 + r j)`, a product of `n - s` factors `1 + y` whose terms `y` sum to `1`.

## Main results

* `TauCeti.pow_le_oneSuccessProb_oddsThreshold`: the value is at least `(n / (n + 1)) ^ n`.
* `TauCeti.exp_neg_one_lt_oneSuccessProb_oddsThreshold`: the value is greater than `1 / e`.
* `TauCeti.oddsThreshold_add_of_eq_one_div_add_one` and
  `TauCeti.oneSuccessProb_oddsThreshold_add_of_eq_one_div_add_one`: if the last `n ≥ 1` trials
  `a, …, a + n - 1` have success probability `1 / (n + 1)`, the threshold is `a` and the value is
  `(n / (n + 1)) ^ n`, whatever the earlier trials.
* `TauCeti.oneSuccessProb_oddsThreshold_one_div_add_one`: for `n ≥ 1` trials of success probability
  `1 / (n + 1)` the value is `(n / (n + 1)) ^ n`.
* `TauCeti.isGLB_oneSuccessProb_oddsThreshold`: `1 / e` is the greatest lower bound of the values.

## References

* P. C. Allaart and J. A. Islas, *A sharp lower bound for choosing the maximum of an independent
  sequence*, arXiv:1511.02211v2 (2016), Theorem 2.2 and Lemma 2.3.
* F. T. Bruss, *A note on bounds for the odds theorem of optimal stopping*, Ann. Probab. 31 (2003),
  1859–1861, for the bound `1 / e`.
-/

public section

open Filter Finset Topology

namespace TauCeti

variable {p : ℕ → ℝ} {n : ℕ}

/-- If the numbers `r j ≥ -1`, `j ∈ t`, have sum `x ≤ 2`, then
`(1 + (1 - x)) * ∏ (1 + r j) ≤ (1 + 1 / (#t + 1)) ^ (#t + 1)`: the terms `1 - x` and `r j` sum
to `1`. -/
private theorem two_sub_sum_mul_prod_one_add_le {ι : Type*} {t : Finset ι} {r : ι → ℝ}
    (hr : ∀ j ∈ t, -1 ≤ r j) (hsum : ∑ j ∈ t, r j ≤ 2) :
    (1 + (1 - ∑ j ∈ t, r j)) * ∏ j ∈ t, (1 + r j) ≤
      (1 + ((#t + 1 : ℕ) : ℝ)⁻¹) ^ (#t + 1) := by
  have h := Real.prod_one_add_le_one_add_div_card_pow (s := insertNone t)
    (r := fun o ↦ o.elim (1 - ∑ j ∈ t, r j) r) (x := 1)
    (forall_mem_insertNone.2 ⟨by simp only [Option.elim_none]; linarith, hr⟩)
    (by simp [sum_insertNone])
  simpa only [prod_insertNone, card_insertNone, Option.elim_none, Option.elim_some, one_div]
    using h

/-- The reciprocal of the value of the odds problem is at most `(1 + 1 / (n - s)) ^ (n - s)`,
where `s` is the odds threshold. -/
private theorem one_le_pow_mul_oneSuccessProb_oddsThreshold (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1)
    (h : ∏ j ∈ Ico 0 n, (1 - p j) ≤ oneSuccessProb p 0 n) :
    1 ≤ (1 + ((n - oddsThreshold p n : ℕ) : ℝ)⁻¹) ^ (n - oddsThreshold p n) *
      oneSuccessProb p (oddsThreshold p n) n := by
  have hs : oddsThreshold p n < n := oddsThreshold_lt (lt_of_prod_le_oneSuccessProb h).ne'
  have hle := prod_le_oneSuccessProb_oddsThreshold ⟨0, h⟩
  have hlt := oneSuccessProb_lt_prod_of_oddsThreshold_lt (Nat.lt_add_one (oddsThreshold p n))
  generalize oddsThreshold p n = s at hs hle hlt ⊢
  have hp' (j : ℕ) (hj : j ∈ Ico (s + 1) n) := hp j (mem_Ico.1 hj).2
  -- After the threshold no trial is a sure success, so the odds are defined there.
  have hA : 0 < ∏ j ∈ Ico (s + 1) n, (1 - p j) :=
    (oneSuccessProb_nonneg (fun j hj ↦ (hp' j hj).1) fun j hj ↦ (hp' j hj).2).trans_lt hlt
  have hp₁ (j : ℕ) (hj : j ∈ Ico (s + 1) n) : 1 - p j ≠ 0 := prod_ne_zero_iff.1 hA.ne' j hj
  have hB := oneSuccessProb_eq_prod_mul_sum_div fun j hj ↦ (sub_ne_zero.1 (hp₁ j hj)).symm
  rw [hB, mul_lt_iff_lt_one_right hA] at hlt
  rw [prod_eq_prod_Ico_succ_bot hs, oneSuccessProb_of_lt hs, hB] at hle
  rw [oneSuccessProb_of_lt hs, hB]
  -- The arithmetic–geometric mean inequality for `1 - x` and the odds after `s`.
  have hAM := two_sub_sum_mul_prod_one_add_le
    (fun j hj ↦ neg_one_lt_zero.le.trans
      (div_nonneg (hp' j hj).1 (sub_nonneg.2 (hp' j hj).2))) (hlt.le.trans one_le_two)
  rw [prod_congr rfl fun j hj ↦ by rw [one_add_div (hp₁ j hj), sub_add_cancel, one_div],
    prod_inv_distrib, Nat.card_Ico, show n - (s + 1) + 1 = n - s by omega] at hAM
  set A := ∏ j ∈ Ico (s + 1) n, (1 - p j)
  set x := ∑ j ∈ Ico (s + 1) n, p j / (1 - p j)
  -- The condition at `s` bounds the value below by `A / (2 - x)`.
  have hV : A ≤ (1 + (1 - x)) * ((1 - p s) * (A * x) + p s * A) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hlt.le)]
  calc 1 = A⁻¹ * A := (inv_mul_cancel₀ hA.ne').symm
    _ ≤ A⁻¹ * ((1 + (1 - x)) * ((1 - p s) * (A * x) + p s * A)) := by gcongr
    _ = (1 + (1 - x)) * A⁻¹ * ((1 - p s) * (A * x) + p s * A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAM
      ((mul_nonneg (sub_nonneg.2 (hp s hs).2) hA.le).trans hle)

/-- **The lower bound for the odds problem.** For success probabilities in `[0, 1]`, suppose that
no success among the trials `0, …, n - 1` is at most as likely as exactly one; when every
`p j < 1` this says that the odds `p j / (1 - p j)` sum to at least `1`. Then the largest
probability of stopping on the last success is at least `(n / (n + 1)) ^ n`. -/
theorem pow_le_oneSuccessProb_oddsThreshold (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1)
    (h : ∏ j ∈ Ico 0 n, (1 - p j) ≤ oneSuccessProb p 0 n) :
    ((n : ℝ) / (n + 1)) ^ n ≤ oneSuccessProb p (oddsThreshold p n) n := by
  have hV : 0 ≤ oneSuccessProb p (oddsThreshold p n) n :=
    oneSuccessProb_nonneg (fun j hj ↦ (hp j (mem_Ico.1 hj).2).1) fun j hj ↦
      (hp j (mem_Ico.1 hj).2).2
  rw [div_add_one_pow_eq_inv, inv_le_iff_one_le_mul₀' (by positivity)]
  exact (one_le_pow_mul_oneSuccessProb_oddsThreshold hp h).trans
    (mul_le_mul_of_nonneg_right (monotone_one_add_inv_pow (α := ℝ) (Nat.sub_le _ _)) hV)

/-- **Bruss's bound `1 / e`.** For success probabilities in `[0, 1]`, if no success among the
trials `0, …, n - 1` is at most as likely as exactly one, then the largest probability of stopping
on the last success is greater than `1 / e`. -/
theorem exp_neg_one_lt_oneSuccessProb_oddsThreshold (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1)
    (h : ∏ j ∈ Ico 0 n, (1 - p j) ≤ oneSuccessProb p 0 n) :
    Real.exp (-1) < oneSuccessProb p (oddsThreshold p n) n :=
  (Real.exp_neg_one_lt_div_add_one_pow n).trans_le (pow_le_oneSuccessProb_oddsThreshold hp h)

/-- A trial of success probability `1 / (n + 1)` has odds `1 / n`, so the odds of trials
`k, …, m - 1` with this probability sum to `(m - k) / n`. -/
private theorem sum_odds_of_eq_one_div_add_one {k m : ℕ}
    (hp : ∀ j ∈ Ico k m, p j = 1 / ((n : ℝ) + 1)) :
    ∑ j ∈ Ico k m, p j / (1 - p j) = ((m - k : ℕ) : ℝ) / n := by
  rw [sum_congr rfl fun j hj ↦ by rw [hp j hj], sum_const, Nat.card_Ico, nsmul_eq_mul]
  field_simp
  simp

/-- The success probability `1 / (n + 1)` is below `1`, unless `n = 0`. -/
private theorem one_div_add_one_lt_one (hn : n ≠ 0) : 1 / ((n : ℝ) + 1) < 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [div_lt_one (by positivity)]
  linarith

/-- If the last `n ≥ 1` trials `a, …, a + n - 1` have success probability `1 / (n + 1)`, then the
odds threshold is `a`, whatever the earlier probabilities: all `n` odds `1 / n` are needed to reach
the sum `1`. -/
theorem oddsThreshold_add_of_eq_one_div_add_one {a : ℕ} (hn : n ≠ 0)
    (hp : ∀ j ∈ Ico a (a + n), p j = 1 / ((n : ℝ) + 1)) : oddsThreshold p (a + n) = a := by
  have hp₁ (j : ℕ) (hj : j ∈ Ico a (a + n)) : p j < 1 := hp j hj ▸ one_div_add_one_lt_one hn
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_oddsThreshold ?_)
  · have hsub := Ico_subset_Ico_left (b := a + n) h.le
    have hle := prod_le_oneSuccessProb_oddsThreshold_of_pos (a.zero_le.trans_lt h)
    rw [prod_le_oneSuccessProb_iff_one_le_sum_div fun j hj ↦ hp₁ j (hsub hj),
      sum_odds_of_eq_one_div_add_one fun j hj ↦ hp j (hsub hj),
      one_le_div (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)), Nat.cast_le] at hle
    omega
  · rw [prod_le_oneSuccessProb_iff_one_le_sum_div hp₁, sum_odds_of_eq_one_div_add_one hp]
    simp [hn]

/-- If the last `n ≥ 1` trials `a, …, a + n - 1` have success probability `1 / (n + 1)`, then the
largest probability of stopping on the last success is `(n / (n + 1)) ^ n`, whatever the earlier
probabilities. -/
theorem oneSuccessProb_oddsThreshold_add_of_eq_one_div_add_one {a : ℕ} (hn : n ≠ 0)
    (hp : ∀ j ∈ Ico a (a + n), p j = 1 / ((n : ℝ) + 1)) :
    oneSuccessProb p (oddsThreshold p (a + n)) (a + n) = ((n : ℝ) / (n + 1)) ^ n := by
  have hq : 1 - 1 / ((n : ℝ) + 1) = n / (n + 1) := by field_simp; ring
  rw [oddsThreshold_add_of_eq_one_div_add_one hn hp, oneSuccessProb_eq_prod_mul_sum_div
    fun j hj ↦ (hp j hj ▸ one_div_add_one_lt_one hn).ne, sum_odds_of_eq_one_div_add_one hp,
    prod_congr rfl fun j hj ↦ by rw [hp j hj, hq]]
  simp [hn, div_pow]

/-- For `n` trials of success probability `1 / (n + 1)` the odds threshold is `0`: all the odds
are needed to reach the sum `1`. -/
theorem oddsThreshold_one_div_add_one (n : ℕ) :
    oddsThreshold (fun _ ↦ 1 / ((n : ℝ) + 1)) n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact oddsThreshold_eq_zero (by simp)
  · simpa using oddsThreshold_add_of_eq_one_div_add_one (a := 0) hn fun _ _ ↦ rfl

/-- **Sharpness of the lower bound.** For `n ≥ 1` trials of success probability `1 / (n + 1)`, the
largest probability of stopping on the last success is exactly `(n / (n + 1)) ^ n`. For `n = 0`
it is `0`. -/
theorem oneSuccessProb_oddsThreshold_one_div_add_one (hn : n ≠ 0) :
    oneSuccessProb (fun _ ↦ 1 / ((n : ℝ) + 1)) (oddsThreshold (fun _ ↦ 1 / ((n : ℝ) + 1)) n) n =
      ((n : ℝ) / (n + 1)) ^ n := by
  simpa only [zero_add] using
    oneSuccessProb_oddsThreshold_add_of_eq_one_div_add_one (a := 0) hn fun _ _ ↦ rfl

/-- **The bound `1 / e` is the best possible.** Over all numbers `m` of trials and all success
probabilities `q` in `[0, 1]` for which no success is at most as likely as exactly one, `1 / e` is
the greatest lower bound of the largest probability of stopping on the last success. -/
theorem isGLB_oneSuccessProb_oddsThreshold :
    IsGLB {v | ∃ (m : ℕ) (q : ℕ → ℝ), (∀ j < m, 0 ≤ q j ∧ q j ≤ 1) ∧
      ∏ j ∈ Ico 0 m, (1 - q j) ≤ oneSuccessProb q 0 m ∧
        v = oneSuccessProb q (oddsThreshold q m) m} (Real.exp (-1)) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨m, q, hq, h, rfl⟩
    exact (exp_neg_one_lt_oneSuccessProb_oddsThreshold hq h).le
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n + 1)) ^ n) atTop (𝓝 (Real.exp (-1))) := by
    simpa only [div_add_one_pow_eq_inv, Real.exp_neg, one_div] using
      (Real.tendsto_one_add_div_pow_exp 1).inv₀ (Real.exp_pos 1).ne'
  refine ge_of_tendsto hlim ((eventually_ne_atTop 0).mono fun n hn ↦ hb ?_)
  refine ⟨n, fun _ ↦ 1 / ((n : ℝ) + 1), fun _ _ ↦ ⟨by positivity, ?_⟩, ?_,
    (oneSuccessProb_oddsThreshold_one_div_add_one hn).symm⟩
  · exact (one_div_add_one_lt_one hn).le
  · rw [prod_le_oneSuccessProb_iff_one_le_sum_div fun _ _ ↦ one_div_add_one_lt_one hn,
      sum_odds_of_eq_one_div_add_one fun _ _ ↦ rfl, Nat.sub_zero,
      div_self (Nat.cast_ne_zero.2 hn)]

end TauCeti
