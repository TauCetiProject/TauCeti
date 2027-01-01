/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Data.Nat.ExactDivisor

/-!
# Rigid divisibility over divisor products

A sequence `c : ℕ → ℕ` of positive integers is rigidly divisible when every prime `p` dividing
some `c n` has an index `m` such that the exponent of `p` in `c n` is the exponent of `p` in
`c m` when `m ∣ n`, and `0` otherwise. Such a sequence is `c n = ∏ d ∣ n, b d` for a pairwise
coprime sequence `b`, since each prime divides exactly one `b m`. For integer sequences, the signs
of such a factorization can be restored by Möbius inversion.

## Main results

* `TauCeti.exists_prod_divisors_eq_coprime_of_rigid`: a rigidly divisible sequence is the
  product over divisors of a pairwise coprime sequence.
* `TauCeti.exists_prod_divisors_eq_of_prod_divisors_eq_natAbs`: restoring the signs.
-/

public section

open scoped ArithmeticFunction.Moebius

namespace TauCeti

/-- **Divisor products of selected prime powers.** Suppose that every prime occurring in `c` at a
positive index satisfies `P` somewhere,
and that `P p m` means that the exponent of `p` in `c n`, `n ≥ 1`, is its exponent in `c m` when
`m ∣ n` and `0` otherwise. Then multiplying the selected parts at the divisors of `n` gives
`c n`. -/
theorem prod_divisors_prod_filter_primeFactors {c : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    [∀ p n, Decidable (P p n)]
    (hP : ∀ p m, P p m → ∀ n, 0 < n →
      (c n).factorization p = if m ∣ n then (c m).factorization p else 0)
    (hrigid : ∀ p, p.Prime → (∃ n, 0 < n ∧ p ∣ c n) → ∃ m, P p m)
    {n : ℕ} (hn : 0 < n) (hc : c n ≠ 0) :
    ∏ d ∈ n.divisors, (∏ p ∈ (c d).primeFactors.filter (fun p ↦ P p d),
      p ^ (c d).factorization p) = c n := by
  classical
  have hb0 : ∀ d, (∏ p ∈ (c d).primeFactors.filter (fun p ↦ P p d),
      p ^ (c d).factorization p) ≠ 0 := fun d ↦
    Finset.prod_ne_zero_iff.2 fun p _ ↦ (Nat.ordProj_pos (c d) p).ne'
  refine Nat.eq_of_factorization_eq (Finset.prod_ne_zero_iff.2 fun d _ ↦ hb0 d) hc
    fun p ↦ ?_
  rw [Nat.factorization_prod fun d _ ↦ hb0 d]
  simp only [FunLike.coe_sum, Finset.sum_apply, TauCeti.Nat.factorization_prod_filter_primeFactors]
  rcases em (∃ m, P p m) with ⟨m, hm⟩ | hex
  · rw [Finset.sum_congr rfl (g := fun d ↦ if d = m then (c d).factorization p else 0)
      fun d hdn ↦ ?_]
    · simp only [Finset.sum_ite_eq', Nat.mem_divisors, ne_eq, hn.ne',
        not_false_eq_true, and_true]
      exact (hP p m hm n hn).symm
    · by_cases hd : P p d
      · by_cases hdm : d = m
        · subst hdm
          simp [hd]
        · -- two different marked indices force the exponent to vanish
          simp only [hd, hdm, ↓reduceIte]
          have hd0 : 0 < d := Nat.pos_of_mem_divisors hdn
          have h1 := hP p m hm d hd0
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · simpa [hd0.ne'] using hP p 0 hm d hd0
          · have h2 := hP p d hd m hm0
            by_cases hmd : m ∣ d
            · have hnd : ¬ d ∣ m := fun h ↦ hdm (Nat.dvd_antisymm h hmd)
              simp only [hmd, ↓reduceIte] at h1
              simp only [hnd, ↓reduceIte] at h2
              exact h1.trans h2
            · simpa [hmd] using h1
      · have hdm : d ≠ m := fun h ↦ hd (by rw [h]; exact hm)
        simp only [hd, hdm, ↓reduceIte]
  · simp only [not_exists] at hex
    rw [Finset.sum_eq_zero fun d _ ↦ by simp only [hex d, ↓reduceIte], eq_comm]
    by_contra h0
    have hp : p.Prime := by_contra fun hp ↦ h0 (Nat.factorization_eq_zero_of_not_prime _ hp)
    obtain ⟨m, hm⟩ := hrigid p hp ⟨n, hn, Nat.dvd_of_factorization_pos h0⟩
    exact hex m hm

/-- A sequence of positive integers in which every prime first appears at an index `m`, and then
with the same exponent exactly at the multiples of `m`, is the product over divisors of a
pairwise coprime sequence. -/
theorem exists_prod_divisors_eq_coprime_of_rigid {c : ℕ → ℕ} (hc : ∀ n, 0 < n → c n ≠ 0)
    (hrigid : ∀ p, p.Prime → (∃ n, 0 < n ∧ p ∣ c n) → ∃ m, 0 < m ∧ 0 < (c m).factorization p ∧
      ∀ n, 0 < n → (c n).factorization p = if m ∣ n then (c m).factorization p else 0) :
    ∃ b : ℕ → ℕ, (∀ n, 0 < n → ∏ d ∈ n.divisors, b d = c n) ∧
      ∀ m n, m ≠ n → (b m).Coprime (b n) := by
  classical
  -- `P p m` says that `m` is the index of the prime `p`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ p m, P p m ↔ 0 < m ∧ 0 < (c m).factorization p ∧
      ∀ n, 0 < n → (c n).factorization p = if m ∣ n then (c m).factorization p else 0 :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩ -- by definition
  have hdvd : ∀ p m m', P p m → P p m' → m ∣ m' := fun p m m' h h' ↦ by
    rw [hP] at h h'
    by_contra hd
    simpa [hd, h'.2.1.ne'] using h.2.2 m' h'.1
  have huniq : ∀ p m m', P p m → P p m' → m = m' :=
    fun p m m' h h' ↦ Nat.dvd_antisymm (hdvd p m m' h h') (hdvd p m' m h' h)
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, ∀ n, b n =
      ∏ p ∈ (c n).primeFactors.filter (fun p ↦ P p n), p ^ (c n).factorization p :=
    ⟨_, fun _ ↦ rfl⟩
  have hb0 : ∀ n, b n ≠ 0 := fun n ↦ by
    rw [hb]; exact Finset.prod_ne_zero_iff.2 fun p _ ↦ (Nat.ordProj_pos (c n) p).ne'
  have hfac : ∀ n q, (b n).factorization q = if P q n then (c n).factorization q else 0 :=
    fun n q ↦ by rw [hb, TauCeti.Nat.factorization_prod_filter_primeFactors]
  refine ⟨b, fun n hn ↦ ?_, fun m n hmn ↦ ?_⟩
  · simp only [hb]
    exact prod_divisors_prod_filter_primeFactors
      (fun p m h ↦ ((hP p m).1 h).2.2)
      (fun p hp h ↦ let ⟨m, hm⟩ := hrigid p hp h; ⟨m, (hP p m).2 hm⟩) hn (hc n hn)
  · refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ hmn ?_
    have key : ∀ k, p ∣ b k → P p k := fun k hk ↦ by
      by_contra h
      simpa [hfac, h] using hp.factorization_pos_of_dvd (hb0 k) hk
    exact huniq p m n (key m hpm) (key n hpn)

/-- An integer sequence, nonzero from the index `1` on, whose absolute values are the products
over divisors of a sequence `c` of natural numbers, is the product over divisors of an integer
sequence with absolute values `c`. -/
theorem exists_prod_divisors_eq_of_prod_divisors_eq_natAbs {x : ℕ → ℤ}
    (hx : ∀ n, 0 < n → x n ≠ 0) {c : ℕ → ℕ}
    (hc : ∀ n, 0 < n → ∏ d ∈ n.divisors, c d = (x n).natAbs) :
    ∃ b : ℕ → ℤ, (∀ n, (b n).natAbs = c n) ∧ ∀ n, 0 < n → ∏ d ∈ n.divisors, b d = x n := by
  classical
  have hc0 : ∀ n, 0 < n → c n ≠ 0 := fun n hn h ↦ Int.natAbs_ne_zero.2 (hx n hn) (by
    rw [← hc n hn]; exact Finset.prod_eq_zero (Nat.mem_divisors_self n hn.ne') h)
  have hM : ∀ n, 0 < n →
      ∏ d ∈ n.divisorsAntidiagonal, ((x d.2).natAbs : ℚ) ^ μ d.1 = (c n : ℚ) :=
    (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
      (f := fun n ↦ (c n : ℚ)) (g := fun n ↦ ((x n).natAbs : ℚ))
      (fun n hn ↦ by exact_mod_cast hc0 n hn)
      (fun n hn ↦ by exact_mod_cast Int.natAbs_ne_zero.2 (hx n hn))).1
      (fun n hn ↦ by exact_mod_cast hc n hn)
  -- the Möbius quotients of `x` in `ℚ`
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℚ, ∀ n, B n = ∏ d ∈ n.divisorsAntidiagonal, (x d.2 : ℚ) ^ μ d.1 :=
    ⟨_, fun _ ↦ rfl⟩
  have habs : ∀ n, 0 < n → |B n| = c n := by
    intro n hn
    rw [hB, ← hM n hn, Finset.abs_prod]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [abs_zpow, Nat.cast_natAbs, Int.cast_abs]
  -- `b n` is `c n` with the sign of `B n`
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℤ, ∀ n, b n = if 0 ≤ B n then (c n : ℤ) else -(c n : ℤ) :=
    ⟨_, fun _ ↦ rfl⟩
  have hbB : ∀ n, 0 < n → (b n : ℚ) = B n := by
    intro n hn
    rw [hb]
    split_ifs with h
    · rw [Int.cast_natCast, ← habs n hn, abs_of_nonneg h]
    · rw [Int.cast_neg, Int.cast_natCast, ← habs n hn, abs_of_neg (not_le.1 h), neg_neg]
  refine ⟨b, fun n ↦ by rw [hb]; split_ifs <;> simp, fun n hn ↦ ?_⟩
  have h := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
    (f := fun n ↦ (b n : ℚ)) (g := fun n ↦ (x n : ℚ))
    (fun k hk ↦ by
      -- beta-reduce
      change (b k : ℚ) ≠ 0
      rw [hbB k hk, ← abs_ne_zero, habs k hk]
      exact_mod_cast hc0 k hk)
    (fun k hk ↦ by exact_mod_cast hx k hk)).2 (fun k hk ↦ by
      -- beta-reduce
      change ∏ d ∈ k.divisorsAntidiagonal, (x d.2 : ℚ) ^ μ d.1 = (b k : ℚ)
      rw [hbB k hk, hB]) n hn
  exact_mod_cast h

end TauCeti
