/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.ExactDivisor

/-!
# Rigid divisibility and Stoll's lemma on the critical orbit of `t ^ 2 + a`

A sequence `c : ℕ → ℕ` of positive integers is rigidly divisible when every prime `p` dividing
some `c n` has an index `m` such that the exponent of `p` in `c n` is the exponent of `p` in
`c m` when `m ∣ n`, and `0` otherwise. Such a sequence is `c n = ∏ d ∣ n, b d` for a pairwise
coprime sequence `b`, since each prime divides exactly one `b m`.

For `a : ℤ` with `-a` not a square, the critical orbit `x n = f^[n] 0` of `f t = t ^ 2 + a` has
nonzero terms and is rigidly divisible: if `m` is the least index with `p ∣ x m` and `e` is the
exponent of `p` in `x m`, then `x (m + j) ≡ x j` modulo `p ^ (e + 1)` for `j ≥ 1`. Stoll's
adjusted critical orbit `c` is `c 1 = -a` and `c n = x n` for `n ≠ 1`; it has the same absolute
values as `x`. Hence the terms of `c` are products over divisors of pairwise coprime integers,
which are the Möbius quotients `∏ d ∣ n, c (n / d) ^ μ d` of `c`.

## Main results

* `TauCeti.exists_prod_divisors_eq_coprime_of_rigid`: a rigidly divisible sequence is the
  product over divisors of a pairwise coprime sequence.
* `TauCeti.iterate_sq_add_ne_zero`: the critical orbit of `t ^ 2 + a` does not vanish.
* `TauCeti.exists_padicValInt_iterate_sq_add_eq_ite`,
  `TauCeti.exists_factorization_natAbs_iterate_sq_add_eq_ite`: the valuations along the orbit.
* `TauCeti.exists_prod_divisors_eq_of_prod_divisors_eq_natAbs`: restoring the signs.
* `TauCeti.exists_padicValInt_ite_neg_iterate_sq_add_eq_ite`: the valuations along Stoll's
  adjusted critical orbit.
* `TauCeti.exists_prod_divisors_eq_iterate_sq_add_isCoprime`: Stoll's lemma, for Stoll's adjusted
  critical orbit (`c 1 = -a`).
* `TauCeti.cast_eq_prod_pow_moebius_of_prod_divisors_eq_iterate_sq_add`: such factors are the
  Möbius quotients of Stoll's adjusted critical orbit.

## References

* M. Stoll, *Galois groups over ℚ of some iterated polynomials*, Arch. Math. (Basel) 59 (1992),
  239–244, Lemma 1.1.
-/

public section

open scoped ArithmeticFunction.Moebius

namespace TauCeti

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
  have hfac : ∀ n q, (b n).factorization q = if P q n then (c n).factorization q else 0 := by
    intro n q
    rw [hb, ← TauCeti.Nat.prodPrimePow_def, TauCeti.Nat.factorization_prodPrimePow]
    by_cases hq : P q n
    · have hmem : q ∈ (c n).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact ((hP q n).1 hq).2.1.ne'
      simp [hmem, hq]
    · simp [hq]
  refine ⟨b, fun n hn ↦ ?_, fun m n hmn ↦ ?_⟩
  · refine Nat.eq_of_factorization_eq (Finset.prod_ne_zero_iff.2 fun d _ ↦ hb0 d) (hc n hn)
      fun p ↦ ?_
    rw [Nat.factorization_prod fun d _ ↦ hb0 d]
    simp only [FunLike.coe_sum, Finset.sum_apply, hfac]
    rcases em (∃ m, P p m) with ⟨m, hm⟩ | hex
    · rw [Finset.sum_congr rfl (g := fun d ↦ if d = m then (c d).factorization p else 0)
        fun d _ ↦ ?_]
      · simp only [Finset.sum_ite_eq', Nat.mem_divisors, ne_eq, hn.ne',
          not_false_eq_true, and_true]
        exact (((hP p m).1 hm).2.2 n hn).symm
      · by_cases hd : P p d
        · obtain rfl := huniq p d m hd hm
          simp [hd]
        · have hdm : d ≠ m := fun h ↦ hd (by rw [h]; exact hm)
          simp only [hd, hdm, ↓reduceIte]
    · simp only [not_exists] at hex
      rw [Finset.sum_eq_zero fun d _ ↦ by simp only [hex d, ↓reduceIte], eq_comm]
      by_contra h0
      have hp : p.Prime := by_contra fun hp ↦ h0 (Nat.factorization_eq_zero_of_not_prime _ hp)
      obtain ⟨m, hm⟩ := hrigid p hp ⟨n, hn, Nat.dvd_of_factorization_pos h0⟩
      exact hex m ((hP p m).2 hm)
  · refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ hmn ?_
    have key : ∀ k, p ∣ b k → P p k := fun k hk ↦ by
      by_contra h
      simpa [hfac, h] using hp.factorization_pos_of_dvd (hb0 k) hk
    exact huniq p m n (key m hpm) (key n hpn)

section Orbit

variable {R : Type*} [CommRing R] {a : R} {x : ℕ → R}

/-- Along a sequence with `x (n + 1) = x n ^ 2 + a`, a congruence `x i ≡ x j` modulo `N`
propagates to `x (i + k) ≡ x (j + k)`. -/
theorem dvd_sub_add_of_sq_add (hx : ∀ n, x (n + 1) = x n ^ 2 + a) {N : R} {i j : ℕ}
    (h : N ∣ x i - x j) (k : ℕ) : N ∣ x (i + k) - x (j + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← add_assoc, ← add_assoc, hx, hx, show x (i + k) ^ 2 + a - (x (j + k) ^ 2 + a) =
      (x (i + k) - x (j + k)) * (x (i + k) + x (j + k)) by ring]
    exact ih.mul_right _

/-- A sequence with `x 0 = 0` and `x (n + 1) = x n ^ 2 + a` is periodic modulo `N` from the
index `1` on, with period `m`, as soon as `N ∣ x m ^ 2`. -/
theorem dvd_sub_mul_add_of_sq_add (hx : ∀ n, x (n + 1) = x n ^ 2 + a) (h0 : x 0 = 0)
    {N : R} {m : ℕ} (hN : N ∣ x m ^ 2) (q j : ℕ) : N ∣ x (q * m + (j + 1)) - x (j + 1) := by
  have hx1 : x 1 = a := by simpa [h0] using hx 0
  have h1 : N ∣ x (m + 1) - x 1 := by
    rw [hx m, hx1]
    simpa using hN
  induction q with
  | zero => simp
  | succ q ih =>
    have h2 := dvd_sub_add_of_sq_add hx h1 (q * m + j)
    rw [show m + 1 + (q * m + j) = (q + 1) * m + (j + 1) by ring,
      show 1 + (q * m + j) = q * m + (j + 1) by ring] at h2
    simpa using dvd_add h2 ih

end Orbit

/-- For a sequence with `x 0 = 0` and `x (n + 1) = x n ^ 2 + a`, and `m` the least positive
index with `p ∣ x m`, the `p`-adic valuation of `x n`, for `n ≥ 1`, is that of `x m` when `m ∣ n`
and `0` otherwise. -/
theorem padicValInt_eq_ite_of_sq_add {a : ℤ} {x : ℕ → ℤ} (hx : ∀ n, x (n + 1) = x n ^ 2 + a)
    (h0 : x 0 = 0)
    {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m) (hpm : (p : ℤ) ∣ x m)
    (hmin : ∀ k, 0 < k → k < m → ¬ (p : ℤ) ∣ x k) (n : ℕ) (hn : 0 < n) :
    padicValInt p (x n) = if m ∣ n then padicValInt p (x m) else 0 := by
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < m ∧ n = q * m + (j + 1) :=
    ⟨(n - 1) / m, (n - 1) % m, Nat.mod_lt _ hm, by rw [← add_assoc, Nat.div_add_mod']; omega⟩
  have hdiv : m ∣ q * m + (j + 1) ↔ j + 1 = m := by
    rw [Nat.dvd_add_right (dvd_mul_left m q)]
    exact ⟨fun h ↦ le_antisymm (by omega) (Nat.le_of_dvd (by omega) h), fun h ↦ h ▸ dvd_rfl⟩
  by_cases hjm : j + 1 = m
  swap
  · simp only [mt hdiv.1 hjm, ↓reduceIte]
    exact padicValInt.eq_zero_of_not_dvd fun h ↦ hmin (j + 1) (by omega) (by omega) (by
      simpa using dvd_sub h (dvd_sub_mul_add_of_sq_add hx h0 (dvd_pow hpm two_ne_zero) q j))
  simp only [hdiv.2 hjm, ↓reduceIte]
  by_cases hm0 : x m = 0
  · have h := dvd_sub_mul_add_of_sq_add hx h0 (N := 0) (m := m) (by simp [hm0]) q j
    rw [zero_dvd_iff, sub_eq_zero, hjm] at h
    rw [hjm, h]
  have he : 1 ≤ padicValInt p (x m) :=
    ((padicValInt_dvd_iff 1 (x m)).1 (by simpa using hpm)).resolve_left hm0
  have hN : (p : ℤ) ^ (padicValInt p (x m) + 1) ∣ x m ^ 2 := by
    refine (pow_dvd_pow (p : ℤ) (show _ + 1 ≤ padicValInt p (x m) * 2 by omega)).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (padicValInt_dvd _) 2
  have hper := dvd_sub_mul_add_of_sq_add hx h0 hN q j
  rw [hjm] at hper ⊢
  have h1 : (p : ℤ) ^ padicValInt p (x m) ∣ x (q * m + m) := by
    simpa using dvd_add ((pow_dvd_pow (p : ℤ) (Nat.le_succ _)).trans hper)
      (padicValInt_dvd (x m))
  have h2 : ¬ (p : ℤ) ^ (padicValInt p (x m) + 1) ∣ x (q * m + m) := fun h ↦ by
    have h3 := ((padicValInt_dvd_iff _ (x m)).1 (by simpa using dvd_sub h hper)).resolve_left
      hm0
    omega
  have hy : x (q * m + m) ≠ 0 := fun h ↦ h2 (by rw [h]; exact dvd_zero _)
  have h4 := ((padicValInt_dvd_iff _ _).1 h1).resolve_left hy
  have h5 : ¬ padicValInt p (x m) + 1 ≤ padicValInt p (x (q * m + m)) :=
    fun h ↦ h2 ((padicValInt_dvd_iff _ _).2 (Or.inr h))
  omega


/-- If `-a` is not a square, the critical orbit of `t ^ 2 + a` has no zero after its start. -/
theorem iterate_sq_add_ne_zero {a : ℤ} (ha : ¬IsSquare (-a)) {n : ℕ} (hn : 0 < n) :
    (fun t : ℤ ↦ t ^ 2 + a)^[n] 0 ≠ 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply']
    intro h
    exact ha ⟨(fun t : ℤ ↦ t ^ 2 + a)^[k] 0, by linear_combination -h⟩

/-- A prime `p` dividing a term of the critical orbit `x` of `t ^ 2 + a` has an index
`m ≥ 1` such that, for `n ≥ 1`, the `p`-adic valuation of `x n` is that
of `x m` when `m ∣ n`, and `0` otherwise. -/
theorem exists_padicValInt_iterate_sq_add_eq_ite {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hdvd : ∃ n, 0 < n ∧ (p : ℤ) ∣ (fun t : ℤ ↦ t ^ 2 + a)^[n] 0) :
    ∃ m, 0 < m ∧ (p : ℤ) ∣ (fun t : ℤ ↦ t ^ 2 + a)^[m] 0 ∧
      ∀ n, 0 < n → padicValInt p ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0) =
        if m ∣ n then padicValInt p ((fun t : ℤ ↦ t ^ 2 + a)^[m] 0) else 0 := by
  classical
  have := Fact.mk hp
  have hs : ∀ n, (fun t : ℤ ↦ t ^ 2 + a)^[n + 1] 0 = ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0) ^ 2 + a :=
    fun n ↦ Function.iterate_succ_apply' _ n 0
  exact ⟨Nat.find hdvd, (Nat.find_spec hdvd).1, (Nat.find_spec hdvd).2, fun n hn ↦
    padicValInt_eq_ite_of_sq_add (x := fun n ↦ (fun t : ℤ ↦ t ^ 2 + a)^[n] 0) hs rfl
      (Nat.find_spec hdvd).1 (Nat.find_spec hdvd).2
      (fun _ hk hkm hpk ↦ Nat.find_min hdvd hkm ⟨hk, hpk⟩) n hn⟩

/-- If `-a` is not a square, a prime `p` dividing a term of the critical orbit `x` of
`t ^ 2 + a` has an index `m ≥ 1` such that, for `n ≥ 1`, the exponent of `p` in `|x n|` is that
in `|x m|` when `m ∣ n`, and `0` otherwise. -/
theorem exists_factorization_natAbs_iterate_sq_add_eq_ite {a : ℤ} (ha : ¬IsSquare (-a))
    {p : ℕ} (hp : p.Prime) (hdvd : ∃ n, 0 < n ∧ p ∣ ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs) :
    ∃ m, 0 < m ∧ 0 < ((fun t : ℤ ↦ t ^ 2 + a)^[m] 0).natAbs.factorization p ∧
      ∀ n, 0 < n → ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs.factorization p =
        if m ∣ n then ((fun t : ℤ ↦ t ^ 2 + a)^[m] 0).natAbs.factorization p else 0 := by
  obtain ⟨n, hn, hpn⟩ := hdvd
  obtain ⟨m, hm, hpm, hv⟩ := exists_padicValInt_iterate_sq_add_eq_ite hp
    ⟨n, hn, Int.ofNat_dvd_left.2 hpn⟩
  refine ⟨m, hm, hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.2 (iterate_sq_add_ne_zero ha hm))
    (Int.ofNat_dvd_left.1 hpm), fun k hk ↦ ?_⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  -- `padicValInt p z` is `padicValNat p z.natAbs` by definition
  exact hv k hk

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

/-- The adjusted critical orbit of `t ^ 2 + a`, with first term `-a`, has the same absolute
values as the critical orbit. -/
theorem natAbs_ite_neg_iterate_sq_add (a : ℤ) (n : ℕ) :
    (if n = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs =
      ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs := by
  split_ifs with h
  · subst h
    simp
  · rfl

/-- Let `c 1 = -a` and `c n = (t ↦ t ^ 2 + a)^[n] 0` for `n ≠ 1`. A prime `p` dividing some
`c n`, `n ≥ 1`, has an index `m ≥ 1` such that, for `n ≥ 1`, the `p`-adic valuation of `c n` is
that of `c m` when `m ∣ n`, and `0` otherwise. -/
theorem exists_padicValInt_ite_neg_iterate_sq_add_eq_ite {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hdvd : ∃ n, 0 < n ∧ (p : ℤ) ∣ (if n = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[n] 0)) :
    let c : ℕ → ℤ := fun n ↦ if n = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[n] 0
    ∃ m, 0 < m ∧ (p : ℤ) ∣ c m ∧
      ∀ n, 0 < n → padicValInt p (c n) = if m ∣ n then padicValInt p (c m) else 0 := by
  let x : ℕ → ℤ := fun n ↦ (fun t : ℤ ↦ t ^ 2 + a)^[n] 0
  let c : ℕ → ℤ := fun n ↦ if n = 1 then -a else x n
  have habs : ∀ n, (c n).natAbs = (x n).natAbs := natAbs_ite_neg_iterate_sq_add a
  have hd : ∀ n, (p : ℤ) ∣ c n ↔ (p : ℤ) ∣ x n := fun n ↦ by
    rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left, habs]
  have hv : ∀ n, padicValInt p (c n) = padicValInt p (x n) := fun n ↦ by
    by_cases h : n = 1
    · subst h
      simp [c, x, padicValInt]
    · simp [c, h]
  obtain ⟨n, hn, hpn⟩ := hdvd
  obtain ⟨m, hm, hpm, h⟩ := exists_padicValInt_iterate_sq_add_eq_ite hp ⟨n, hn, (hd n).1 hpn⟩
  refine ⟨m, hm, (hd m).2 hpm, fun k hk ↦ ?_⟩
  dsimp only
  rw [hv, hv]
  exact h k hk

/-- **Stoll's lemma.** Let `c 1 = -a` and `c n = (t ↦ t ^ 2 + a)^[n] 0` for `n ≠ 1`, the adjusted
critical orbit of `t ^ 2 + a`. If `-a` is not a square, the terms of `c` are products over
divisors of pairwise coprime integers. -/
theorem exists_prod_divisors_eq_iterate_sq_add_isCoprime {a : ℤ} (ha : ¬IsSquare (-a)) :
    ∃ b : ℕ → ℤ, (∀ n, 0 < n → ∏ d ∈ n.divisors, b d =
      if n = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[n] 0) ∧
      ∀ m n, m ≠ n → IsCoprime (b m) (b n) := by
  obtain ⟨bN, hprod, hcop⟩ := exists_prod_divisors_eq_coprime_of_rigid
    (c := fun n ↦ ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs)
    (fun n hn ↦ Int.natAbs_ne_zero.2 (iterate_sq_add_ne_zero ha hn))
    (fun _ hp h ↦ exists_factorization_natAbs_iterate_sq_add_eq_ite ha hp h)
  have habs : ∀ n, (if n = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs =
      ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs := natAbs_ite_neg_iterate_sq_add a
  obtain ⟨b, hnat, hb⟩ := exists_prod_divisors_eq_of_prod_divisors_eq_natAbs
    (x := fun n ↦ if n = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[n] 0)
    (fun n hn ↦ Int.natAbs_ne_zero.1 (by
      rw [habs]
      exact Int.natAbs_ne_zero.2 (iterate_sq_add_ne_zero ha hn)))
    (fun n hn ↦ (hprod n hn).trans (habs n).symm)
  refine ⟨b, hb, fun m n hmn ↦ ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  -- `Int.gcd` is the `Nat.gcd` of the absolute values
  change Nat.gcd (b m).natAbs (b n).natAbs = 1
  rw [hnat, hnat]
  exact hcop m n hmn

/-- Let `c 1 = -a` and `c n = (t ↦ t ^ 2 + a)^[n] 0` for `n ≠ 1`, the adjusted critical orbit of
`t ^ 2 + a`. If `-a` is not a square, a sequence whose products over divisors are the terms of
`c` is the sequence of Möbius quotients of `c`. -/
theorem cast_eq_prod_pow_moebius_of_prod_divisors_eq_iterate_sq_add {a : ℤ}
    (ha : ¬IsSquare (-a)) {b : ℕ → ℤ}
    (hb : ∀ n, 0 < n → ∏ d ∈ n.divisors, b d =
      if n = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[n] 0) {n : ℕ}
    (hn : 0 < n) :
    (b n : ℚ) = ∏ d ∈ n.divisorsAntidiagonal,
      ((if d.2 = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[d.2] 0 : ℤ) : ℚ) ^ μ d.1 := by
  have hc0 : ∀ k, 0 < k → (if k = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[k] 0) ≠ 0 := by
    intro k hk
    rw [← Int.natAbs_ne_zero, natAbs_ite_neg_iterate_sq_add, Int.natAbs_ne_zero]
    exact iterate_sq_add_ne_zero ha hk
  have hb0 : ∀ k, 0 < k → b k ≠ 0 := fun k hk h ↦ hc0 k hk
    (by rw [← hb k hk]; exact Finset.prod_eq_zero (Nat.mem_divisors_self k hk.ne') h)
  exact ((ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
    (f := fun k ↦ (b k : ℚ))
    (g := fun k ↦ ((if k = 1 then -a else (fun t : ℤ ↦ t ^ 2 + a)^[k] 0 : ℤ) : ℚ))
    (fun k hk ↦ by exact_mod_cast hb0 k hk)
    (fun k hk ↦ by exact_mod_cast hc0 k hk)).1
    (fun k hk ↦ by exact_mod_cast hb k hk) n hn).symm

end TauCeti
