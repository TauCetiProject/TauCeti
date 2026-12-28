/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed base-`b` digits

An integer combination `∑ k, c k * b ^ k` of the powers of `b` whose digits all satisfy
`|c k| < b` vanishes only if every digit vanishes. Equivalently, two integers written in base `b`
with digits whose differences are below `b` in absolute value agree only if the digits agree.
Mathlib's `Nat.ofDigits_inj_of_len_eq` is the version for natural digits in `[0, b)`.

Such a combination of `n` digits has absolute value at most `b ^ n - 1`. Reading the digits
modulo `b ^ n - 1`, a cyclic rotation of a periodic digit sequence multiplies the number by a
power of `b`, and a nonzero digit sequence with digit sum zero gives a number of absolute value
strictly between `0` and `b ^ n - 1`, hence not divisible by `b ^ n - 1`. These are the digit
estimates behind non-divisibility statements for exponents of characters of finite fields.

## Main results

* `Int.eq_zero_of_sum_mul_pow_eq_zero`: if `∑ k, c k * b ^ k = 0` and every `|c k| < b`, then
  `c = 0`.
* `Int.eq_of_sum_range_mul_pow_eq`: if `∑ k < n, c k * b ^ k = ∑ k < n, d k * b ^ k` and every
  `|c k - d k| < b`, then `c k = d k` for every `k < n`.
* `Int.sum_mul_eq_mul_of_sum_mul_sum_range_mul_pow_eq`: a product of an integer matrix and a
  vector is a given multiple of a vector if this holds after packing the rows of the matrix and
  the vector as signed digits, when the entries are small compared with `b`.
* `Int.abs_sum_mul_pow_le`: if every `|c k| < b`, then `|∑ k, c k * b ^ k| ≤ b ^ n - 1`.
* `Int.pow_mul_sum_range_add_mul_pow_modEq`: for a sequence `g` of period `D`, rotating its first
  `D` digits by `j` places multiplies `∑ k < D, g k * b ^ k` by `b ^ (-j)` modulo `b ^ D - 1`.
* `Int.dvd_sum_range_sub_mul_pow_of_dvd`: if `(b ^ D - 1) / (b ^ d - 1)`, for `d ∣ D`, divides a
  number with `D`-periodic digits, then `b ^ D - 1` divides its difference with its rotation by
  `D - d` digits.
* `Int.not_dvd_sum_mul_pow_of_sum_eq_zero`: if every `|c k| < b`, the digits sum to zero and not
  all vanish, then `b ^ n - 1` does not divide `∑ k, c k * b ^ k`.
* `Int.eq_of_forall_ediv_pow_emod_eq`: an integer is determined by its quotient by `q ^ J` and its
  base-`q` digits `x / q ^ J' % q` in the places `J' < J`.
* `Int.sub_eq_pow_mul_sub_ediv_pow_of_forall_ediv_pow_emod_eq`: two integers with the same
  base-`q` digits in the places `J' < J` differ by `q ^ J` times the difference of their quotients
  by `q ^ J`.
-/

public section

open Finset

namespace Int

/-- Signed base-`b` digits are unique: if `∑ k, c k * b ^ k = 0` and every digit satisfies
`|c k| < b`, then every digit vanishes. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {n : ℕ} {b : ℤ} {c : Fin n → ℤ} (hc : ∀ k, |c k| < b)
    (h : ∑ k, c k * b ^ (k : ℕ) = 0) : c = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have hsum : c 0 + (∑ k : Fin n, c k.succ * b ^ (k : ℕ)) * b = 0 := by
      simpa [Fin.sum_univ_succ, pow_succ, sum_mul, mul_assoc] using h
    have h0 : c 0 = 0 :=
      eq_zero_of_abs_lt_dvd ⟨-∑ k : Fin n, c k.succ * b ^ (k : ℕ), by linear_combination hsum⟩
        (hc 0)
    have hb : b ≠ 0 := ((abs_nonneg _).trans_lt (hc 0)).ne'
    rw [h0, zero_add, mul_eq_zero, or_iff_left hb] at hsum
    have hs : c ∘ Fin.succ = 0 := ih (fun k => hc k.succ) hsum
    ext k
    exact Fin.cases h0 (fun k => congrFun hs k) k

/-- Two integers written with `n` signed base-`b` digits agree only if the digits agree, as soon
as the differences of the digits satisfy `|c k - d k| < b`. The digits are indexed by the natural
numbers `k < n`. -/
theorem eq_of_sum_range_mul_pow_eq {n : ℕ} {b : ℤ} {c d : ℕ → ℤ}
    (hcd : ∀ k < n, |c k - d k| < b)
    (h : ∑ k ∈ range n, c k * b ^ k = ∑ k ∈ range n, d k * b ^ k) {k : ℕ} (hk : k < n) :
    c k = d k := by
  have hz := eq_zero_of_sum_mul_pow_eq_zero (c := fun k : Fin n ↦ c k - d k)
    (fun k ↦ hcd k k.isLt) (by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (c k - d k) * b ^ k) n]
      simp only [sub_mul, sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (congrFun hz ⟨k, hk⟩)

/-- **Comparing a product of a matrix and a vector with a multiple of a vector on packed rows.**
Pack each row `m j` of an integer matrix and a vector `y` into the integers with the signed
base-`b` digits `m j i` and `y i`, for `i < n`. If the entries of `m`, of the vectors `x` and `y`
and the scalar `s` have absolute value at most `B`, and `(#t + 1) * B ^ 2 < b`, then the
combination `∑ j ∈ t, x j * m j i` of the rows is `s * y i` in every coordinate `i < n` as soon as
the same combination of the packed rows is `s` times the packed `y`: one equation between
integers replaces `n` equations. -/
theorem sum_mul_eq_mul_of_sum_mul_sum_range_mul_pow_eq {ι : Type*} {t : Finset ι} {n : ℕ}
    {b B : ℤ} {m : ι → ℕ → ℤ} {x : ι → ℤ} {y : ℕ → ℤ} {s : ℤ}
    (hm : ∀ j ∈ t, ∀ i < n, |m j i| ≤ B) (hx : ∀ j ∈ t, |x j| ≤ B) (hy : ∀ i < n, |y i| ≤ B)
    (hs : |s| ≤ B) (hb : (#t + 1) * B ^ 2 < b)
    (h : ∑ j ∈ t, x j * ∑ i ∈ range n, m j i * b ^ i = s * ∑ i ∈ range n, y i * b ^ i)
    {i : ℕ} (hi : i < n) : ∑ j ∈ t, x j * m j i = s * y i := by
  refine eq_of_sum_range_mul_pow_eq (b := b) (c := fun i ↦ ∑ j ∈ t, x j * m j i)
    (d := fun i ↦ s * y i) (fun i hi ↦ ?_) ?_ hi
  · -- The digits of the two sides differ by at most `#t * B ^ 2 + B ^ 2`.
    have hB : 0 ≤ B := (abs_nonneg s).trans hs
    have h1 : |∑ j ∈ t, x j * m j i| ≤ #t * B ^ 2 :=
      calc |∑ j ∈ t, x j * m j i| ≤ ∑ j ∈ t, |x j * m j i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ t, B ^ 2 := sum_le_sum fun j hj ↦ by
          rw [abs_mul, sq]
          exact mul_le_mul (hx j hj) (hm j hj i hi) (abs_nonneg _) hB
        _ = #t * B ^ 2 := by rw [sum_const, nsmul_eq_mul]
    have h2 : |s * y i| ≤ B ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hs (hy i hi) (abs_nonneg _) hB
    linarith [abs_sub (∑ j ∈ t, x j * m j i) (s * y i)]
  · -- Exchanging the two sums turns the packed equation into the equation of the digit sums.
    simp only [mul_sum] at h
    simp only [sum_mul]
    rw [sum_comm]
    simpa only [mul_assoc] using h

/-- A combination `∑ k, c k * b ^ k` of `n` signed base-`b` digits, all with `|c k| < b`, has
absolute value at most `b ^ n - 1`. -/
theorem abs_sum_mul_pow_le {n : ℕ} {b : ℤ} {c : Fin n → ℤ} (hc : ∀ k, |c k| < b) :
    |∑ k, c k * b ^ (k : ℕ)| ≤ b ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : 0 < b := (abs_nonneg _).trans_lt (hc 0)
    have hS := mul_le_mul_of_nonneg_right (ih fun k => hc k.succ) hb.le
    have hsum : ∑ k, c k * b ^ (k : ℕ) = c 0 + (∑ k : Fin n, c k.succ * b ^ (k : ℕ)) * b := by
      simp [Fin.sum_univ_succ, pow_succ, sum_mul, mul_assoc]
    rw [hsum, pow_succ]
    have := abs_add_le (c 0) ((∑ k : Fin n, c k.succ * b ^ (k : ℕ)) * b)
    rw [abs_mul, abs_of_pos hb] at this
    linarith [hc 0]

/-- Rotating the digits of a periodic sequence multiplies by a power of the base modulo
`b ^ D - 1`: if `g (k + D) = g k` for every `k`, then
`b ^ j * ∑ k < D, g (k + j) * b ^ k ≡ ∑ k < D, g k * b ^ k [ZMOD b ^ D - 1]`. -/
theorem pow_mul_sum_range_add_mul_pow_modEq {g : ℕ → ℤ} {D : ℕ} (hg : ∀ k, g (k + D) = g k)
    (b : ℤ) (j : ℕ) :
    b ^ j * ∑ k ∈ range D, g (k + j) * b ^ k ≡ ∑ k ∈ range D, g k * b ^ k [ZMOD b ^ D - 1] := by
  induction j with
  | zero => simp [Int.ModEq.refl]
  | succ j ih =>
    have h1 := sum_range_succ' (fun k => g (k + j) * b ^ k) D
    have h2 := sum_range_succ (fun k => g (k + j) * b ^ k) D
    simp only [zero_add, pow_zero, mul_one] at h1 h2
    rw [add_comm D j, hg] at h2
    have key : b * ∑ k ∈ range D, g (k + (j + 1)) * b ^ k =
        ∑ k ∈ range D, g (k + j) * b ^ k + (b ^ D - 1) * g j := by
      rw [mul_sum]
      have h3 : ∀ k, b * (g (k + (j + 1)) * b ^ k) = g (k + 1 + j) * b ^ (k + 1) := by
        intro k
        rw [show k + (j + 1) = k + 1 + j by omega, pow_succ]
        ring
      simp_rw [h3]
      linear_combination -h1 + h2
    have hrot : b ^ (j + 1) * ∑ k ∈ range D, g (k + (j + 1)) * b ^ k =
        b ^ j * ∑ k ∈ range D, g (k + j) * b ^ k + (b ^ D - 1) * (b ^ j * g j) := by
      rw [pow_succ, mul_assoc, key]
      ring
    rw [hrot]
    exact (Int.add_mul_emod_self_left _ _ _).trans ih

/-- If `(b ^ D - 1) / (b ^ d - 1)` divides the number `∑ k < D, g k * b ^ k` with `D`-periodic
digits `g`, for a divisor `d` of `D`, then the number is congruent modulo `b ^ D - 1` to its
rotation by `D - d` digits: `b ^ D - 1` divides `∑ k < D, (g (k + (D - d)) - g k) * b ^ k`. -/
theorem dvd_sum_range_sub_mul_pow_of_dvd {g : ℕ → ℤ} {D d : ℕ} (hg : ∀ k, g (k + D) = g k)
    (hdD : d ∣ D) (b : ℤ) (h : (b ^ D - 1) / (b ^ d - 1) ∣ ∑ k ∈ range D, g k * b ^ k) :
    b ^ D - 1 ∣ ∑ k ∈ range D, (g (k + (D - d)) - g k) * b ^ k := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  have hdD' : d ≤ D := Nat.le_of_dvd hD hdD
  set y := ∑ k ∈ range D, g k * b ^ k
  set y' := ∑ k ∈ range D, g (k + (D - d)) * b ^ k
  have hbd : b ^ d - 1 ∣ b ^ D - 1 := by
    obtain ⟨t, rfl⟩ := hdD
    simpa [pow_mul] using sub_dvd_pow_sub_pow (b ^ d) 1 t
  have hmul : b ^ D - 1 ∣ (b ^ d - 1) * y := by
    rw [← Int.mul_ediv_cancel' hbd]
    exact mul_dvd_mul_left _ h
  have hrot : b ^ D - 1 ∣ y - b ^ (D - d) * y' :=
    (pow_mul_sum_range_add_mul_pow_modEq hg b (D - d)).dvd
  have hpow : b ^ d * b ^ (D - d) = b ^ D := by rw [← pow_add, Nat.add_sub_cancel' hdD']
  have hlin : ∑ k ∈ range D, (g (k + (D - d)) - g k) * b ^ k =
      -((b ^ D - 1) * y' + b ^ d * (y - b ^ (D - d) * y') - (b ^ d - 1) * y) := by
    simp only [sub_mul, sum_sub_distrib, y, y']
    linear_combination (-y') * hpow
  rw [hlin]
  exact dvd_neg.2 (dvd_sub (dvd_add (dvd_mul_right _ _) (hrot.mul_left _)) hmul)

/-- A nonzero signed digit sequence with digit sum zero, all of whose digits satisfy
`|c k| < b`, gives an integer `∑ k, c k * b ^ k` that `b ^ n - 1` does not divide: its absolute
value lies strictly between `0` and `b ^ n - 1`. -/
theorem not_dvd_sum_mul_pow_of_sum_eq_zero {n : ℕ} {b : ℤ} {c : Fin n → ℤ}
    (hc : ∀ k, |c k| < b) (hs : ∑ k, c k = 0) (h0 : c ≠ 0) :
    ¬b ^ n - 1 ∣ ∑ k, c k * b ^ (k : ℕ) := by
  intro hdvd
  have hne : ∑ k, c k * b ^ (k : ℕ) ≠ 0 := fun h => h0 (eq_zero_of_sum_mul_pow_eq_zero hc h)
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 h0
  have hb : 1 < b := by
    have := hc k₀
    have : 0 < |c k₀| := abs_pos.2 hk₀
    omega
  have hshift : ∑ k, c k * b ^ (k : ℕ) = ∑ k, c k * (b ^ (k : ℕ) - 1) := by
    simp [mul_sub, sum_sub_distrib, hs]
  have hlt : |∑ k, c k * (b ^ (k : ℕ) - 1)| < b ^ n - 1 := by
    calc |∑ k, c k * (b ^ (k : ℕ) - 1)| ≤ ∑ k, |c k * (b ^ (k : ℕ) - 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, (b - 1) * (b ^ (k : ℕ) - 1) := by
        refine sum_le_sum fun k _ => ?_
        have hpow : 0 ≤ b ^ (k : ℕ) - 1 := sub_nonneg.2 (one_le_pow₀ hb.le)
        rw [abs_mul, abs_of_nonneg hpow]
        exact mul_le_mul_of_nonneg_right (by linarith [hc k]) hpow
      _ < ∑ k : Fin n, (b - 1) * b ^ (k : ℕ) :=
        sum_lt_sum_of_nonempty ⟨k₀, mem_univ _⟩ fun k _ => by nlinarith
      _ = b ^ n - 1 := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => b ^ k), mul_comm, geom_sum_mul]
  rw [hshift] at hdvd hne
  exact absurd (Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hdvd)) (not_le.2 hlt)

/-- An integer is determined by its quotient by `q ^ J` and its base-`q` digits in the places
`J' < J`, for a nonnegative base `q`. -/
private theorem eq_of_forall_ediv_pow_emod_eq_of_nonneg {q : ℤ} (hq : 0 ≤ q) {x y : ℤ} :
    ∀ {J : ℕ}, (∀ J' < J, x / q ^ J' % q = y / q ^ J' % q) → x / q ^ J = y / q ^ J → x = y
  | 0, _, h => by simpa using h
  | J + 1, hd, h => by
    refine eq_of_forall_ediv_pow_emod_eq_of_nonneg hq (J := J) (fun J' hJ' ↦ hd J' (by omega)) ?_
    have hx := Int.mul_ediv_add_emod (x / q ^ J) q
    have hy := Int.mul_ediv_add_emod (y / q ^ J) q
    rw [Int.ediv_ediv_of_nonneg (pow_nonneg hq J), ← pow_succ] at hx hy
    rw [← hx, ← hy, h, hd J (by omega)]

/-- An integer is determined by its quotient by `q ^ J` and its base-`q` digits
`x / q ^ J' % q` in the places `J' < J`. -/
theorem eq_of_forall_ediv_pow_emod_eq {q x y : ℤ} {J : ℕ}
    (hd : ∀ J' < J, x / q ^ J' % q = y / q ^ J' % q) (h : x / q ^ J = y / q ^ J) : x = y := by
  rcases le_total 0 q with hq | hq
  · exact eq_of_forall_ediv_pow_emod_eq_of_nonneg hq hd h
  -- for `q = -b`, dividing by `q ^ k` is dividing by `b ^ k` up to the sign `(-1) ^ k`
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ q = -b := ⟨-q, by omega, by ring⟩
  have hdiv (z : ℤ) (k : ℕ) : z / (-b) ^ k = (-1) ^ k * (z / b ^ k) := by
    rcases neg_one_pow_eq_or ℤ k with hk | hk <;> simp [neg_pow b, hk, Int.ediv_neg]
  refine eq_of_forall_ediv_pow_emod_eq_of_nonneg hb (J := J) (fun J' hJ' ↦ ?_) ?_
  · have h' := hd J' hJ'
    rw [hdiv, hdiv, Int.emod_neg, Int.emod_neg] at h'
    rcases neg_one_pow_eq_or ℤ J' with hk | hk
    · simpa [hk] using h'
    · simp only [hk, neg_one_mul] at h'
      exact Int.neg_modEq_neg.1 h'
  · rw [hdiv, hdiv] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h

/-- Two integers with the same base-`q` digits `x / q ^ J' % q` in the places `J' < J` differ by
`q ^ J` times the difference of their quotients by `q ^ J`. -/
theorem sub_eq_pow_mul_sub_ediv_pow_of_forall_ediv_pow_emod_eq {q x y : ℤ} {J : ℕ}
    (hd : ∀ J' < J, x / q ^ J' % q = y / q ^ J' % q) :
    x - y = q ^ J * (x / q ^ J - y / q ^ J) := by
  rcases eq_or_ne q 0 with rfl | hq
  · -- for `q = 0` the digit in the place `0` is the integer itself
    rcases J with _ | J
    · simp
    · simpa [sub_eq_zero] using hd 0 (Nat.succ_pos J)
  have h := eq_of_forall_ediv_pow_emod_eq (q := q) (J := J) (x := x)
    (y := y + q ^ J * (x / q ^ J - y / q ^ J)) (fun J' hJ' ↦ by
      obtain ⟨d, rfl⟩ : ∃ d, J = J' + (d + 1) := ⟨J - J' - 1, by omega⟩
      rw [hd J' hJ', pow_add, mul_assoc, Int.add_mul_ediv_left _ _ (pow_ne_zero _ hq),
        pow_succ', mul_assoc, Int.add_mul_emod_self_left])
    (by rw [Int.add_mul_ediv_left _ _ (pow_ne_zero _ hq)]; ring)
  linear_combination h

end Int
