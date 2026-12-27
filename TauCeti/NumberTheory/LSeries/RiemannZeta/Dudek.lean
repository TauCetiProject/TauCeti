/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Step
public import TauCeti.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Prime gaps with an explicit coefficient of one

Under the Riemann hypothesis, `(x, x + √x log x]` contains a prime for
every real `x ≥ 4`. For `x ≥ 65536` this follows from the stronger counting
conclusion for that interval. A finite chain of primes covers the rest.
For each step from `p` to a prime `q`, the integer `k` certifies `log p ≥ k / 6`
via `2 ^ k ≤ p ^ 4` and `log 2 ≥ 2 / 3`.

In the other direction, `(x - √x log x, x]` contains a prime for all `x ≥ 2`.
In particular this implies the respective bounds with coefficients `4 / π`
and `8 / 5` of Dudek and Ramaré–Saouter.

## References

* A. W. Dudek, *On the Riemann Hypothesis and the Difference Between Primes*,
  arXiv:1402.6417v2, Theorem 2.
-/

public section

open Real Finset

namespace TauCeti

private def Cover (a b : ℕ) : Prop :=
  ∀ x : ℝ, a ≤ x → x < b → ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + √x * log x

private theorem Cover.join {a b c : ℕ} (hab : Cover a b) (hbc : Cover b c) : Cover a c := by
  intro x hax hxc
  rcases lt_or_ge x (b : ℝ) with h | h
  · exact hab x hax h
  · exact hbc x h hxc

private theorem primeStep (p q k : ℕ)
    (h : 2 ^ k ≤ p ^ 4 ∧ 36 * (q - p) ^ 2 ≤ p * k ^ 2) (hq : q.Prime) :
    Cover p q := by
  rintro x hpx hxq
  refine ⟨q, hq, hxq, ?_⟩
  obtain ⟨hpow, hgap⟩ := h
  have hpq : p ≤ q := Nat.cast_le (α := ℝ) |>.mp (hpx.trans hxq.le)
  have hp : 1 ≤ p := by
    by_contra! he
    rw [show p = 0 by omega, zero_pow (by decide)] at hpow
    exact not_le_of_gt (by positivity) hpow
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hl : (k : ℝ) / 6 ≤ log x := by
    have hl' := log_le_log (by positivity : 0 < (2 : ℝ) ^ k)
      (show (2 : ℝ) ^ k ≤ (p : ℝ) ^ 4 by exact_mod_cast hpow)
    rw [log_pow, log_pow, Nat.cast_ofNat] at hl'
    have ht : (k : ℝ) * (2 / 3) ≤ k * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
    linarith [log_le_log (by linarith) hpx]
  have hd : (q : ℝ) - p ≤ √p * (k / 6 : ℝ) := by
    have hg : (36 : ℝ) * ((q - p : ℕ) : ℝ) ^ 2 ≤ p * (k : ℝ) ^ 2 := by
      exact_mod_cast hgap
    rw [Nat.cast_sub hpq] at hg
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith
  have he : √p * (k / 6 : ℝ) ≤ √x * log x :=
    mul_le_mul (sqrt_le_sqrt hpx) hl (by positivity) (sqrt_nonneg _)
  linarith

private theorem cover4 : Cover 4 53 := by
  refine (primeStep 4 5 8 (by decide) (by norm_num)).join ?_
  refine (primeStep 5 7 9 (by decide) (by norm_num)).join ?_
  refine (primeStep 7 11 11 (by decide) (by norm_num)).join ?_
  refine (primeStep 11 17 13 (by decide) (by norm_num)).join ?_
  refine (primeStep 17 23 16 (by decide) (by norm_num)).join ?_
  refine (primeStep 23 37 18 (by decide) (by norm_num)).join ?_
  exact primeStep 37 53 20 (by decide) (by norm_num)

private theorem cover53 : Cover 53 467 := by
  refine (primeStep 53 79 22 (by decide) (by norm_num)).join ?_
  refine (primeStep 79 113 25 (by decide) (by norm_num)).join ?_
  refine (primeStep 113 157 27 (by decide) (by norm_num)).join ?_
  refine (primeStep 157 211 29 (by decide) (by norm_num)).join ?_
  refine (primeStep 211 283 30 (by decide) (by norm_num)).join ?_
  refine (primeStep 283 367 32 (by decide) (by norm_num)).join ?_
  exact primeStep 367 467 34 (by decide) (by norm_num)

private theorem cover467 : Cover 467 1831 := by
  refine (primeStep 467 593 35 (by decide) (by norm_num)).join ?_
  refine (primeStep 593 739 36 (by decide) (by norm_num)).join ?_
  refine (primeStep 739 911 38 (by decide) (by norm_num)).join ?_
  refine (primeStep 911 1103 39 (by decide) (by norm_num)).join ?_
  refine (primeStep 1103 1321 40 (by decide) (by norm_num)).join ?_
  refine (primeStep 1321 1567 41 (by decide) (by norm_num)).join ?_
  exact primeStep 1567 1831 42 (by decide) (by norm_num)

private theorem cover1831 : Cover 1831 4643 := by
  refine (primeStep 1831 2137 43 (by decide) (by norm_num)).join ?_
  refine (primeStep 2137 2473 44 (by decide) (by norm_num)).join ?_
  refine (primeStep 2473 2843 45 (by decide) (by norm_num)).join ?_
  refine (primeStep 2843 3229 45 (by decide) (by norm_num)).join ?_
  refine (primeStep 3229 3659 46 (by decide) (by norm_num)).join ?_
  refine (primeStep 3659 4129 47 (by decide) (by norm_num)).join ?_
  exact primeStep 4129 4643 48 (by decide) (by norm_num)

private theorem cover4643 : Cover 4643 9257 := by
  refine (primeStep 4643 5179 48 (by decide) (by norm_num)).join ?_
  refine (primeStep 5179 5749 49 (by decide) (by norm_num)).join ?_
  refine (primeStep 5749 6367 49 (by decide) (by norm_num)).join ?_
  refine (primeStep 6367 7027 50 (by decide) (by norm_num)).join ?_
  refine (primeStep 7027 7727 51 (by decide) (by norm_num)).join ?_
  refine (primeStep 7727 8467 51 (by decide) (by norm_num)).join ?_
  exact primeStep 8467 9257 52 (by decide) (by norm_num)

private theorem cover9257 : Cover 9257 16033 := by
  refine (primeStep 9257 10079 52 (by decide) (by norm_num)).join ?_
  refine (primeStep 10079 10957 53 (by decide) (by norm_num)).join ?_
  refine (primeStep 10957 11867 53 (by decide) (by norm_num)).join ?_
  refine (primeStep 11867 12841 54 (by decide) (by norm_num)).join ?_
  refine (primeStep 12841 13859 54 (by decide) (by norm_num)).join ?_
  refine (primeStep 13859 14929 55 (by decide) (by norm_num)).join ?_
  exact primeStep 14929 16033 55 (by decide) (by norm_num)

private theorem cover16033 : Cover 16033 25253 := by
  refine (primeStep 16033 17191 55 (by decide) (by norm_num)).join ?_
  refine (primeStep 17191 18413 56 (by decide) (by norm_num)).join ?_
  refine (primeStep 18413 19661 56 (by decide) (by norm_num)).join ?_
  refine (primeStep 19661 20983 57 (by decide) (by norm_num)).join ?_
  refine (primeStep 20983 22349 57 (by decide) (by norm_num)).join ?_
  refine (primeStep 22349 23767 57 (by decide) (by norm_num)).join ?_
  exact primeStep 23767 25253 58 (by decide) (by norm_num)

private theorem cover25253 : Cover 25253 37123 := by
  refine (primeStep 25253 26783 58 (by decide) (by norm_num)).join ?_
  refine (primeStep 26783 28351 58 (by decide) (by norm_num)).join ?_
  refine (primeStep 28351 29989 59 (by decide) (by norm_num)).join ?_
  refine (primeStep 29989 31687 59 (by decide) (by norm_num)).join ?_
  refine (primeStep 31687 33427 59 (by decide) (by norm_num)).join ?_
  refine (primeStep 33427 35251 60 (by decide) (by norm_num)).join ?_
  exact primeStep 35251 37123 60 (by decide) (by norm_num)

private theorem cover37123 : Cover 37123 51893 := by
  refine (primeStep 37123 39047 60 (by decide) (by norm_num)).join ?_
  refine (primeStep 39047 41051 61 (by decide) (by norm_num)).join ?_
  refine (primeStep 41051 43103 61 (by decide) (by norm_num)).join ?_
  refine (primeStep 43103 45197 61 (by decide) (by norm_num)).join ?_
  refine (primeStep 45197 47353 61 (by decide) (by norm_num)).join ?_
  refine (primeStep 47353 49597 62 (by decide) (by norm_num)).join ?_
  exact primeStep 49597 51893 62 (by decide) (by norm_num)

private theorem cover51893 : Cover 51893 66889 := by
  refine (primeStep 51893 54217 62 (by decide) (by norm_num)).join ?_
  refine (primeStep 54217 56611 62 (by decide) (by norm_num)).join ?_
  refine (primeStep 56611 59107 63 (by decide) (by norm_num)).join ?_
  refine (primeStep 59107 61657 63 (by decide) (by norm_num)).join ?_
  refine (primeStep 61657 64237 63 (by decide) (by norm_num)).join ?_
  exact primeStep 64237 66889 63 (by decide) (by norm_num)

/-- A finite prime cover for the real interval `[4, 66889)`. -/
private theorem exists_prime_le_add_sqrt_mul_log_of_lt {x : ℝ} (hx : 4 ≤ x) (hx' : x < 66889) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + √x * log x := by
  suffices h : Cover 4 66889 from h x (by norm_num; exact hx) (by norm_num; linarith)
  refine cover4.join ?_
  refine cover53.join ?_
  refine cover467.join ?_
  refine cover1831.join ?_
  refine cover4643.join ?_
  refine cover9257.join ?_
  refine cover16033.join ?_
  refine cover25253.join ?_
  refine cover37123.join ?_
  exact cover51893

/-- A prime strictly above each real starting point from four onwards. -/
theorem exists_prime_le_add_sqrt_mul_log_of_riemannHypothesis (h : RiemannHypothesis)
    {x : ℝ} (hx : 4 ≤ x) : ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + √x * log x := by
  rcases lt_or_ge x 65536 with hlt | hge
  · exact exists_prime_le_add_sqrt_mul_log_of_lt hx (by linarith)
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  have hc := sqrt_div_log_lt_card_primes_of_riemannHypothesis h hge
  have hn := Nat.cast_pos.mp ((div_pos (sqrt_pos.mpr hx₀) hl).trans hc)
  obtain ⟨q, hq⟩ := card_pos.mp hn
  obtain ⟨hm, hp⟩ := mem_filter.mp hq
  obtain ⟨hlq, hqu⟩ := mem_Ioc.mp hm
  exact ⟨q, hp, (Nat.floor_lt hx₀.le).mp hlq, (Nat.le_floor_iff (by positivity)).mp hqu⟩

/-- The next prime after any prime greater than three is at distance
at most the square root of the smaller prime times its natural logarithm. -/
theorem primeGap_le_sqrt_mul_log_of_riemannHypothesis (h : RiemannHypothesis)
    (n : ℕ) (hp : 3 < Nat.nth Nat.Prime n) :
    let p : ℝ := Nat.nth Nat.Prime n
    (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ √p * log p := by
  let p := Nat.nth Nat.Prime n
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p from hp)
  obtain ⟨q, hq, hpq, hd⟩ := exists_prime_le_add_sqrt_mul_log_of_riemannHypothesis h hp'
  have hc : n + 1 ≤ Nat.count Nat.Prime q :=
    (Nat.primeCounting_nth_prime n).ge.trans
      (Nat.count_monotone _ (Nat.succ_le_of_lt (by exact_mod_cast hpq : p < q)))
  have hnext := (Nat.nth_monotone Nat.infinite_setOfPred_prime hc).trans_eq (Nat.nth_count hq)
  exact sub_le_iff_le_add'.mpr ((Nat.cast_le.mpr hnext).trans hd)

private theorem exists_prime_below_of_lt_five {x : ℝ} (hx : 2 ≤ x) (hx' : x < 5) :
    ∃ p : ℕ, p.Prime ∧ x - √x * log x < p ∧ (p : ℝ) ≤ x := by
  rcases lt_or_ge x 3 with h | h
  · refine ⟨2, Nat.prime_two, ?_, by simpa⟩
    have hl : 2 / 3 ≤ log x := by linarith [log_two_gt_d9, log_le_log (by norm_num) hx]
    have hd : 3 / 2 * (x - 2) < √x := lt_sqrt_of_sq_lt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le)])
    norm_num
    linarith [mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)]
  · refine ⟨3, Nat.prime_three, ?_, by simpa⟩
    have hl : 1 ≤ log x := by
      have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3)
        (show (2 : ℝ) ^ 3 ≤ x ^ 2 by nlinarith)
      rw [log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at ht
      linarith [log_two_gt_d9]
    have hd : x - 3 < √x := lt_sqrt_of_sq_lt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx'.le)])
    norm_num
    linarith [le_mul_of_one_le_right (sqrt_nonneg x) hl]

/-- The backwards interval of the same width works starting at two. -/
theorem exists_prime_gt_sub_sqrt_mul_log_of_riemannHypothesis (h : RiemannHypothesis)
    {x : ℝ} (hx : 2 ≤ x) : ∃ p : ℕ, p.Prime ∧ x - √x * log x < p ∧ (p : ℝ) ≤ x := by
  rcases lt_or_ge x 5 with hlt | hge
  · exact exists_prime_below_of_lt_five hx hlt
  let z := x - √x * log x
  rcases lt_or_ge z 4 with hz | hz
  · have hz' : z < (5 : ℝ) := by linarith
    exact ⟨5, Nat.prime_five, by simpa using hz', by simpa⟩
  obtain ⟨p, hp, hpz, hle⟩ := exists_prime_le_add_sqrt_mul_log_of_riemannHypothesis h hz
  have hl := log_nonneg (show 1 ≤ z by linarith)
  have hzx : z ≤ x := sub_le_self x (mul_nonneg (sqrt_nonneg _) (log_nonneg (by linarith)))
  have hm := mul_le_mul (sqrt_le_sqrt hzx) (log_le_log (by linarith) hzx) hl (sqrt_nonneg _)
  exact ⟨p, hp, hpz, hle.trans (by unfold z at *; linarith only [hm])⟩

/-- **Dudek's theorem** on primes in short intervals under RH. -/
theorem dudek_of_riemannHypothesis (h : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - 4 / π * √x * log x < p ∧ (p : ℝ) ≤ x := by
  obtain ⟨p, hp, h₁, h₂⟩ := exists_prime_gt_sub_sqrt_mul_log_of_riemannHypothesis h hx
  refine ⟨p, hp, lt_of_le_of_lt (sub_le_sub_left ?_ _) h₁, h₂⟩
  refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sqrt_nonneg _) ?_)
    (log_nonneg (by linarith))
  rw [le_div_iff₀ pi_pos]
  linarith [pi_lt_four]

/-- The Ramaré–Saouter constant follows by enlarging Dudek's interval. -/
theorem ramare_saouter_of_riemannHypothesis (h : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - 8 / 5 * √x * log x < p ∧ (p : ℝ) ≤ x := by
  obtain ⟨p, hp, h₁, h₂⟩ := dudek_of_riemannHypothesis h hx
  refine ⟨p, hp, lt_of_le_of_lt (sub_le_sub_left ?_ _) h₁, h₂⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    (log_nonneg (by linarith))
  rw [div_le_iff₀ pi_pos]
  linarith [pi_gt_three]

end TauCeti
