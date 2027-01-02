/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Operations
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith

/-!
# Powers of natural numbers

A natural number `n ≠ 1` either is not a power of `b`, or is a power `b ^ k` with a positive
exponent `k`, because `b ^ 0 = 1`. Moreover, any natural number `n` that is not a power of `b` has
a prime divisor distinct from `b`; for a prime `p`, this makes the powers of `p` exactly the
natural numbers with no prime divisor other than `p`.

A difference `q ^ n - q ^ i` of two powers of one base `q` with `i ≤ n` factors as
`q ^ i * (q ^ (n - i) - 1)`. For positive bases `b < a` and `n ≥ 3`, we also bound differences
`a ^ n - b ^ n` of powers of two bases below by `(a + b) * a ^ (n - 2)`. Finally, a bound
`p ^ (a * k) ≤ C * p ^ (b * k)` holding for every `k` forces `a ≤ b` when `1 < p`. Sums of numbers
below powers of two stay below the next power of two: `a < 2 ^ m` and `b < 2 ^ n` give
`a + b + 1 < 2 ^ (max m n + 1)`, and a square is at most twice the matching power of two:
`n ^ 2 ≤ 2 ^ (n + 1)`. The powers of `q` are `1` and the multiples of `q` whose quotient by `q` is
again a power of `q`.

For `b > 1` and `n ≠ 0` the number `b ^ n - 1` is not zero (an instance, so that `ZMod (b ^ n - 1)`
is finite), and `(b ^ n - 1) (b ^ n + 1) = b ^ (2 n) - 1` relates these moduli for the exponents
`n` and `2 n`.

## Main results

* `Nat.forall_ne_pow_or_exists_pos_eq_pow`: the dichotomy above. Its consumer is the case split
  on the coefficients of the universal normalised logarithm in
  `TauCeti/RingTheory/FormalGroup/ExponentTwo/Universal.lean`, whose free coefficients sit in the
  degrees `n ≥ 2` that are not powers of two.
* `Nat.exists_prime_dvd_ne_of_forall_ne_pow`: every `n` not of the form `b ^ k` has a prime divisor
  `q ≠ b`.
* `Nat.Prime.forall_prime_ne_not_dvd_iff_exists_pow_eq`: for a prime `p`, a natural number has no
  prime divisor distinct from `p` if and only if it is a power of `p`.
* `Nat.pow_sub_pow_eq_pow_mul_pow_sub_one`: `q ^ n - q ^ i = q ^ i * (q ^ (n - i) - 1)` for
  `i ≤ n`.
* `Nat.neZero_pow_sub_one`: the instance `NeZero (b ^ n - 1)` for `1 < b` and `n ≠ 0`.
* `Nat.pow_sub_one_mul_pow_add_one`: `(b ^ n - 1) (b ^ n + 1) = b ^ (2 n) - 1`.
* `Nat.pow_add_lt_pow_add`: for `a < b` and `b > 1`, raising both bases to the same power
  `k > 1` strictly increases their difference.
* `Nat.add_mul_pow_sub_two_lt_pow_sub_pow`: the strict lower bound above.
* `Nat.le_of_forall_pow_mul_le_mul_pow`: if `p ^ (a * k) ≤ C * p ^ (b * k)` for every `k`, where
  `1 < p`, then `a ≤ b`; exponential growth rates are compared by their exponents.
* `Nat.pow_add_pow_eq_two_mul_add_two_iff`: for `p` dividing `q ≠ 0`, two powers of
  `p` have sum `2 * q + 2` if and only if `p = 2` and they are `2` and `2 * q`.
* `Nat.mem_range_pow_iff`: a natural number is a power of `q` iff it is `1` or `q` times a power
  of `q`.
* `Nat.add_add_one_lt_two_pow_max_add_one`: `a + b + 1 < 2 ^ (max m n + 1)` when `a < 2 ^ m` and
  `b < 2 ^ n`.
* `Nat.add_le_pow_two_pow`: `a + k ≤ a ^ (2 ^ k)` for `2 ≤ a`.
* `Nat.two_mul_add_add_one_le_add_mul_pow`: `2 * (i + j) + 1 ≤ i + (i + 1) * q ^ j` for `3 ≤ q`.
* `Nat.sq_le_two_pow_add_one`: `n ^ 2 ≤ 2 ^ (n + 1)`.
* `Nat.pow_dvd_iff_forall_dvd_div_pow`: `p ^ k ∣ n` iff `p ∣ n / p ^ j` for every `j < k`.
-/

public section

namespace Nat

/-- A natural number `n ≠ 1` either is not a power of `b`, or is `b ^ k` for some `k > 0`. -/
theorem forall_ne_pow_or_exists_pos_eq_pow {b n : ℕ} (hn : n ≠ 1) :
    (∀ k : ℕ, n ≠ b ^ k) ∨ ∃ k, 0 < k ∧ n = b ^ k := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain ⟨k, hk⟩ := not_forall_not.mp h
  exact ⟨k, Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [hk, h0, pow_zero]), hk⟩

/-- Any natural number `n` that is not a power of `b` has a prime divisor distinct from `b`. -/
theorem exists_prime_dvd_ne_of_forall_ne_pow {b n : ℕ} (hpow : ∀ k, n ≠ b ^ k) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ b := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases eq_or_ne b 2 with rfl | hb
    · exact ⟨3, Nat.prime_three, dvd_zero 3, by decide⟩
    · exact ⟨2, Nat.prime_two, dvd_zero 2, hb.symm⟩
  · by_contra! h
    exact hpow n.primeFactorsList.length
      (Nat.eq_prime_pow_of_unique_prime_dvd hn fun {q} hq hdvd ↦ h q hq hdvd)

/-- A natural number has no prime divisor distinct from a prime `p` if and only if it is a power of
`p`. -/
theorem Prime.forall_prime_ne_not_dvd_iff_exists_pow_eq {p k : ℕ} (hp : p.Prime) :
    (∀ q : ℕ, q.Prime → q ≠ p → ¬ q ∣ k) ↔ ∃ n : ℕ, p ^ n = k := by
  refine ⟨fun hno ↦ ?_, fun ⟨n, hn⟩ q hq hqp hqd ↦
    hqp (Nat.prime_eq_prime_of_dvd_pow hq hp (hn ▸ hqd))⟩
  by_contra! hpow
  obtain ⟨q, hq, hqk, hqp⟩ := exists_prime_dvd_ne_of_forall_ne_pow fun n h ↦ hpow n h.symm
  exact hno q hq hqp hqk

/-- For `i ≤ n`, the difference `q ^ n - q ^ i` of two powers of `q` is `q ^ i` times the
decremented power `q ^ (n - i) - 1`. -/
theorem pow_sub_pow_eq_pow_mul_pow_sub_one {q i n : ℕ} (hi : i ≤ n) :
    q ^ n - q ^ i = q ^ i * (q ^ (n - i) - 1) := by
  rw [← pow_sub_mul_pow q hi, Nat.mul_sub, Nat.mul_one, mul_comm (q ^ (n - i))]

/-- For natural numbers `a < b` with `1 < b`, the difference between their `k`-th powers
strictly exceeds `b - a` for `1 < k`. The additive form avoids truncated subtraction. -/
theorem pow_add_lt_pow_add {a b k : ℕ} (hab : a < b) (hb : 1 < b) (hk : 1 < k) :
    a ^ k + b < b ^ k + a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : m ≠ 0 := by omega
  -- The difference of the bases grows strictly when scaled by b ^ m.
  have h := Nat.mul_lt_mul_of_pos_right (hb.trans_le (Nat.le_self_pow hm b))
    (Nat.sub_pos_of_lt hab)
  rw [one_mul, Nat.mul_sub] at h
  have := Nat.mul_le_mul_right a (Nat.pow_le_pow_left hab.le m)
  rw [pow_succ, pow_succ]
  omega

/-- For a base `b > 1` and a positive exponent `n`, the number `b ^ n - 1` is not zero. This is
the modulus of `ZMod (b ^ n - 1)`, the exponents of a character of order `b ^ n - 1`. -/
instance neZero_pow_sub_one {b n : ℕ} [Fact (1 < b)] [NeZero n] : NeZero (b ^ n - 1) :=
  ⟨by have := Nat.one_lt_pow (NeZero.ne n) (Fact.out : 1 < b); omega⟩

/-- A base `b` with `b ^ n - 1 ≠ 0` is positive. -/
theorem pos_of_neZero_pow_sub_one (n : ℕ) {b : ℕ} [NeZero (b ^ n - 1)] : 0 < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := NeZero.ne (0 ^ n - 1)
    rcases n with _ | n <;> simp at this
  · exact hb

/-- `(b ^ n - 1) (b ^ n + 1) = b ^ (2 n) - 1`: multiplication by `b ^ n + 1` maps `ZMod (b ^ n - 1)`
into `ZMod (b ^ (2 n) - 1)` (`ZMod.mulCastHom`). -/
theorem pow_sub_one_mul_pow_add_one (b n : ℕ) :
    (b ^ n - 1) * (b ^ n + 1) = b ^ (2 * n) - 1 := by
  rw [mul_comm, ← mul_self_tsub_one, ← pow_add, two_mul]

/-- For positive bases `b < a` and `n ≥ 3`, `a ^ n - b ^ n` strictly exceeds
`(a + b) * a ^ (n - 2) = a ^ (n - 1) + b * a ^ (n - 2)`. -/
theorem add_mul_pow_sub_two_lt_pow_sub_pow {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hn : 3 ≤ n) : (a + b) * a ^ (n - 2) < a ^ n - b ^ n := by
  have hpow : b ^ (n - 2) < a ^ (n - 2) :=
    Nat.pow_lt_pow_left hba (by omega)
  have ha : a ^ n = a ^ (n - 2) * a ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have hb' : b ^ n = b ^ (n - 2) * b ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have hsq : a + b ≤ a ^ 2 - b ^ 2 := by
    rw [pow_two_sub_pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hmul := mul_le_mul_right (a ^ (n - 2)) hsq
  have hstrict := Nat.mul_lt_mul_of_pos_right hpow (Nat.pow_pos hb : 0 < b ^ 2)
  have hfactor : (a ^ 2 - b ^ 2) * a ^ (n - 2) + a ^ (n - 2) * b ^ 2 = a ^ n := by
    rw [mul_comm (a ^ (n - 2)) (b ^ 2), ← add_mul,
      Nat.sub_add_cancel (Nat.pow_le_pow_left hba.le 2), ha, mul_comm]
  omega

/-- If `1 < p` and either `D < e` or `D < j`, then `D < (p ^ e + 1) * p ^ j`. -/
theorem lt_add_one_mul_pow_of_lt {p D e j : ℕ} (hp : 1 < p) (h : D < e ∨ D < j) :
    D < (p ^ e + 1) * p ^ j := by
  rcases h with he | hj
  · exact lt_of_lt_of_le (he.trans ((Nat.lt_pow_self hp).trans (Nat.lt_succ_self _)))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (zero_lt_one.trans hp)))
  · exact lt_of_lt_of_le (hj.trans (Nat.lt_pow_self hp))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- **Exponential growth rates are compared by their exponents**: if
`p ^ (a * k) ≤ C * p ^ (b * k)` for every `k`, where `1 < p`, then `a ≤ b`. -/
theorem le_of_forall_pow_mul_le_mul_pow {p a b C : ℕ} (hp : 1 < p)
    (h : ∀ k, p ^ (a * k) ≤ C * p ^ (b * k)) : a ≤ b := by
  by_contra hab
  have hlt : C * p ^ (b * C) < p ^ (a * C) :=
    calc C * p ^ (b * C) < p ^ C * p ^ (b * C) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self hp) (Nat.pow_pos (by omega))
      _ = p ^ ((b + 1) * C) := by rw [← pow_add, add_mul, one_mul, add_comm]
      _ ≤ p ^ (a * C) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  exact (h C).not_gt hlt

/-- If `a < 2 ^ m` and `b < 2 ^ n`, then `a + b + 1 < 2 ^ (max m n + 1)`. -/
theorem add_add_one_lt_two_pow_max_add_one {a b m n : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ n) :
    a + b + 1 < 2 ^ (max m n + 1) := by
  have := Nat.pow_le_pow_right Nat.two_pos (le_max_left m n)
  have := Nat.pow_le_pow_right Nat.two_pos (le_max_right m n)
  rw [pow_succ]
  omega

/-- A square is at most twice the corresponding power of two: `n ^ 2 ≤ 2 ^ (n + 1)`. -/
theorem sq_le_two_pow_add_one (n : ℕ) : n ^ 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have := Nat.lt_two_pow_self (n := m)
    rw [add_sq, one_pow, mul_one, pow_succ 2 (m + 1)]
    rw [pow_succ 2 m] at ih
    omega

/-- A natural number is a power of `q` exactly when it is `1` or a multiple of `q` whose quotient
by `q` is a power of `q`. -/
theorem mem_range_pow_iff {q n : ℕ} :
    n ∈ Set.range (q ^ ·) ↔ n = 1 ∨ q ∣ n ∧ n / q ∈ Set.range (q ^ ·) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · constructor
    · rintro ⟨_ | j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨dvd_pow_self 0 j.succ_ne_zero, 1, by simp⟩
    · rintro (rfl | ⟨⟨m, rfl⟩, -⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp⟩
  constructor
  · rintro ⟨_ | j, rfl⟩
    · exact Or.inl (pow_zero q)
    · exact Or.inr ⟨dvd_pow_self q j.succ_ne_zero, j, by simp [pow_succ, Nat.mul_div_cancel _ hq]⟩
  · rintro (rfl | ⟨⟨m, rfl⟩, j, hj⟩)
    · exact ⟨0, pow_zero q⟩
    · refine ⟨j + 1, ?_⟩
      rw [Nat.mul_div_cancel_left _ hq] at hj
      simp only [pow_succ', hj]

/-- `p ^ k` divides `n` exactly when `p` divides `n / p ^ j` for every `j < k`. For a prime `p`
these quotients modulo `p` are the last `k` base-`p` digits of `n`. -/
theorem pow_dvd_iff_forall_dvd_div_pow {p n k : ℕ} : p ^ k ∣ n ↔ ∀ j < k, p ∣ n / p ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, forall_lt_succ_right, ← ih]
    exact ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, Nat.dvd_div_of_mul_dvd h⟩,
      fun ⟨h, h'⟩ ↦ Nat.mul_dvd_of_dvd_div h h'⟩

/-- For a number `p` dividing a nonzero number `q`, the sum of two powers of `p` is `2 * q + 2`
if and only if `p = 2` and the two powers are `2` and `2 * q`, in some order. -/
theorem pow_add_pow_eq_two_mul_add_two_iff {p q i j : ℕ} (hpq : p ∣ q) (hq : q ≠ 0) :
    p ^ i + p ^ j = 2 * q + 2 ↔
      p = 2 ∧ (p ^ i = 2 ∧ p ^ j = 2 * q ∨ p ^ i = 2 * q ∧ p ^ j = 2) := by
  refine ⟨fun h ↦ ?_, by omega⟩
  wlog hij : i ≤ j generalizing i j
  · obtain ⟨h2, h'⟩ := this (i := j) (j := i) (by omega) (le_of_not_ge hij)
    exact ⟨h2, by omega⟩
  have h2q : p ∣ 2 * q := dvd_mul_of_dvd_right hpq 2
  rcases eq_or_ne i 0 with rfl | hi
  · rw [pow_zero] at h
    rcases eq_or_ne j 0 with rfl | hj
    · rw [pow_zero] at h
      omega
    · have hpj : p ^ j = 2 * q + 1 := by omega
      have h1 : p ∣ 2 * q + 1 := by
        rw [← hpj]
        exact dvd_pow_self p hj
      obtain rfl := Nat.dvd_one.1 ((Nat.dvd_add_right h2q).1 h1)
      rw [one_pow] at h
      omega
  have hpi : p ∣ p ^ i := dvd_pow_self p hi
  have h2 : p ∣ 2 := (Nat.dvd_add_right h2q).1 (h ▸ dvd_add hpi (hpi.trans (pow_dvd_pow p hij)))
  obtain rfl | rfl := (Nat.dvd_prime Nat.prime_two).1 h2
  · rw [one_pow, one_pow] at h
    omega
  -- `2 ^ i` divides `2 * (q + 1)` with `q + 1` odd, so `i = 1`
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hdvd : 2 ^ (k + 1) ∣ 2 * (q + 1) := by
    rw [mul_add, mul_one, ← h]
    exact dvd_add dvd_rfl (pow_dvd_pow 2 hij)
  rw [pow_succ', Nat.mul_dvd_mul_iff_left Nat.two_pos] at hdvd
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨rfl, Or.inl (by omega)⟩
  · have := (dvd_pow_self 2 hk).trans hdvd
    omega

/-- Iterated squaring of a natural number at least two dominates repeated increment. -/
theorem add_le_pow_two_pow {a : ℕ} (ha : 2 ≤ a) (k : ℕ) : a + k ≤ a ^ (2 ^ k) := by
  have h : StrictMono (fun n : ℕ => a ^ n) := fun _ _ hmn => Nat.pow_lt_pow_right ha hmn
  calc
    a + k = k + a ^ 1 := by rw [Nat.pow_one, Nat.add_comm]
    _ ≤ a ^ (k + 1) := h.add_le_nat k 1
    _ ≤ a ^ (2 ^ k) := h.monotone k.lt_two_pow_self

/-- For `3 ≤ q`, the exponent `i + (i + 1) * q ^ j` is at least `2 * (i + j) + 1`. For `q = 2` this
fails, for instance at `i = 0`, `j = 1`. -/
theorem two_mul_add_add_one_le_add_mul_pow {q : ℕ} (hq : 3 ≤ q) (i j : ℕ) :
    2 * (i + j) + 1 ≤ i + (i + 1) * q ^ j := by
  have h : 1 + j * 2 ≤ q ^ j :=
    (one_add_le_pow_of_two_add_nonneg (Nat.zero_le _) j).trans (Nat.pow_le_pow_left hq j)
  nlinarith

end Nat
