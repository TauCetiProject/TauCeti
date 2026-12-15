/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

/-!
# Martin's arithmetic expression for the weight-two newspace dimension

G. Martin gave an explicit formula for the dimension `g⁺(N)` of the space of weight-two newforms
on `Γ₀(N)` with trivial character. It is built from five multiplicative functions of `N`, each
determined by an explicit value at every prime power `p ^ e`:

* `s(p ^ e)`: `1 - 1/p` for `e = 1`, `1 - 1/p - 1/p²` for `e = 2`, and `(1 - 1/p)(1 - 1/p²)` for
  `e ≥ 3`;
* `v∞(p ^ e)`: `0` for odd `e`, `p - 2` for `e = 2`, and `p ^ (e/2 - 2) (p - 1)²` for even `e ≥ 4`;
* `v₂(p ^ e)`: for `e = 1, 2, 3` the values `-1, -1, 1` at `p = 2`, `0, -1, 0` at `p ≡ 1 mod 4`
  and `-2, 1, 0` at `p ≡ 3 mod 4`, and `0` for `e ≥ 4`;
* `v₃(p ^ e)`: for `e = 1, 2, 3` the values `-1, -1, 1` at `p = 3`, `0, -1, 0` at `p ≡ 1 mod 3`
  and `-2, 1, 0` at `p ≡ 2 mod 3`, and `0` for `e ≥ 4`;
* the Möbius factor: `-1` for `e = 1` and `0` for `e ≥ 2`.

With `(S, I, A, B, M)` the products of these local factors over the prime factorization of
`N > 0`, Martin's Theorem 1 at weight two reads

```text
g⁺(N) = N S / 12 - I / 2 - A / 4 - B / 3 + M.
```

This file defines the local table `TauCeti.martinLocalTerms p e : Fin 5 → ℚ`, its coordinatewise
product `TauCeti.martinTerms N` over the factorization of `N`, and the right-hand side
`TauCeti.martinValue N`. It is purely arithmetic: no space of modular forms enters, and the
identification of `martinValue N` with the actual newspace dimension is a separate comparison
theorem. The Möbius coordinate of `martinTerms N` is the Möbius function `μ N`.

The file also proves Martin's bound for the expression: `12 · martinValue N ≤ N + 1` for every
`N`, with equality exactly when `N = 35` or `N` is a prime congruent to `11` modulo `12`. Combined
with that comparison theorem, this bounds `g⁺(N)` by the level alone.

## Main definitions

* `TauCeti.martinLocalTerms p e`: the five local factors `(s, v∞, v₂, v₃, μ)` at `p ^ e`; it is
  `1` at `e = 0` and `0` for a nonprime `p` and `e > 0`.
* `TauCeti.martinTerms N`: the coordinatewise product of the local factors over the
  factorization of `N`.
* `TauCeti.martinValue N`: `N S / 12 - I / 2 - A / 4 - B / 3 + M` for `N > 0`, and `0` at `N = 0`
  as a total-function convention.

## Main results

* `TauCeti.martinLocalTerms_of_prime`: the prime-power table.
* `TauCeti.martinTerms_mul`, `TauCeti.martinTerms_prime_pow`: `martinTerms` is multiplicative on
  coprime arguments and equals the local table at a prime power.
* `TauCeti.martinTerms_apply_four`: the Möbius coordinate is `μ N`.
* `TauCeti.martinValue_prime`, `TauCeti.twelve_mul_martinValue_prime_of_mod_twelve_eq_eleven`: the
  expression at a prime level, and its value `(p + 1) / 12` at primes `p ≡ 11 mod 12`.
* `TauCeti.martinValue_eleven`, `TauCeti.martinValue_thirty`, `TauCeti.martinValue_thirtyFive`:
  the values `1`, `1` and `3` at levels `11`, `30` and `35`.
* `TauCeti.twelve_mul_martinValue_le`, `TauCeti.twelve_mul_martinValue_eq_add_one_iff`: Martin's
  bound `12 · martinValue N ≤ N + 1` and its equality case.

## References

* G. Martin, *Dimensions of the spaces of cuspforms and newforms on `Γ₀(N)` and `Γ₁(N)`*,
  J. Number Theory 112 (2005), 298–331, Definitions 1A–1D, Theorem 1 and Theorem 2.
-/

public section

open Finset

open scoped ArithmeticFunction.Moebius

namespace TauCeti

/-! ### The local table -/

/-- Martin's five local factors `(s, v∞, v₂, v₃, μ)` at the prime power `p ^ e`, as a vector in
`ℚ⁵` (Martin, Definitions 1A–1D and the Möbius term of Theorem 1). At exponent `0` it is the
all-ones vector, and for a nonprime `p` and `e > 0` it is the zero vector. -/
def martinLocalTerms (p e : ℕ) : Fin 5 → ℚ :=
  if e = 0 then 1 else if ¬ p.Prime then 0 else
    ![if e = 1 then 1 - 1 / (p : ℚ) else if e = 2 then 1 - 1 / (p : ℚ) - 1 / (p : ℚ) ^ 2 else
        (1 - 1 / (p : ℚ)) * (1 - 1 / (p : ℚ) ^ 2),
      if e % 2 = 1 then 0 else if e = 2 then (p : ℚ) - 2 else
        (p : ℚ) ^ (e / 2 - 2) * ((p : ℚ) - 1) ^ 2,
      if p = 2 then (if e = 1 ∨ e = 2 then -1 else if e = 3 then 1 else 0)
        else if p % 4 = 1 then (if e = 2 then -1 else 0)
        else (if e = 1 then -2 else if e = 2 then 1 else 0),
      if p = 3 then (if e = 1 ∨ e = 2 then -1 else if e = 3 then 1 else 0)
        else if p % 3 = 1 then (if e = 2 then -1 else 0)
        else (if e = 1 then -2 else if e = 2 then 1 else 0),
      if e = 1 then -1 else 0]

/-- At exponent zero the local table is the all-ones vector, for every `p` including nonprime
ones such as `p = 0`. -/
@[simp]
theorem martinLocalTerms_zero_right (p : ℕ) : martinLocalTerms p 0 = 1 := by
  simp [martinLocalTerms]

theorem martinLocalTerms_of_not_prime {p e : ℕ} (hp : ¬ p.Prime) (he : e ≠ 0) :
    martinLocalTerms p e = 0 := by
  simp [martinLocalTerms, hp, he]

/-- The prime-power table of Martin's local factors. -/
theorem martinLocalTerms_of_prime {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    martinLocalTerms p e =
      ![if e = 1 then 1 - 1 / (p : ℚ) else if e = 2 then 1 - 1 / (p : ℚ) - 1 / (p : ℚ) ^ 2 else
          (1 - 1 / (p : ℚ)) * (1 - 1 / (p : ℚ) ^ 2),
        if e % 2 = 1 then 0 else if e = 2 then (p : ℚ) - 2 else
          (p : ℚ) ^ (e / 2 - 2) * ((p : ℚ) - 1) ^ 2,
        if p = 2 then (if e = 1 ∨ e = 2 then -1 else if e = 3 then 1 else 0)
          else if p % 4 = 1 then (if e = 2 then -1 else 0)
          else (if e = 1 then -2 else if e = 2 then 1 else 0),
        if p = 3 then (if e = 1 ∨ e = 2 then -1 else if e = 3 then 1 else 0)
          else if p % 3 = 1 then (if e = 2 then -1 else 0)
          else (if e = 1 then -2 else if e = 2 then 1 else 0),
        if e = 1 then -1 else 0] := by
  simp [martinLocalTerms, hp, he]

/-- At a prime `p`, the Möbius coordinate of the local table is the Möbius function of `p ^ e`. -/
theorem martinLocalTerms_apply_four {p : ℕ} (hp : p.Prime) (e : ℕ) :
    martinLocalTerms p e 4 = μ (p ^ e) := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · rw [martinLocalTerms_of_prime hp he, ArithmeticFunction.moebius_apply_prime_pow hp he]
    split_ifs <;> simp

/-- At a prime `p` the local table at exponent one is `(1 - 1/p, 0, v₂(p), v₃(p), -1)`, where
`v₂(p)` is `-1`, `0` or `-2` according as `p = 2`, `p ≡ 1 mod 4` or `p ≡ 3 mod 4`, and `v₃(p)` is
`-1`, `0` or `-2` according as `p = 3`, `p ≡ 1 mod 3` or `p ≡ 2 mod 3`. -/
theorem martinLocalTerms_prime_one {p : ℕ} (hp : p.Prime) :
    martinLocalTerms p 1 =
      ![1 - 1 / (p : ℚ), 0, if p = 2 then -1 else if p % 4 = 1 then 0 else -2,
        if p = 3 then -1 else if p % 3 = 1 then 0 else -2, -1] := by
  ext i
  fin_cases i <;> simp [martinLocalTerms_of_prime hp one_ne_zero]

/-- The local table at `2 ^ 2`; the order-two correction `-1` at `p = 2` differs from the value
`1` at a prime `p ≡ 3 mod 4`. -/
theorem martinLocalTerms_two_two : martinLocalTerms 2 2 = ![1 / 4, 0, -1, 1, 0] := by
  ext i
  fin_cases i <;> norm_num [martinLocalTerms_of_prime Nat.prime_two two_ne_zero]

/-- The local table at `3 ^ 2`; the order-three correction `-1` at `p = 3` differs from the value
`1` at a prime `p ≡ 2 mod 3`. -/
theorem martinLocalTerms_three_two : martinLocalTerms 3 2 = ![5 / 9, 1, 1, -1, 0] := by
  ext i
  fin_cases i <;> norm_num [martinLocalTerms_of_prime Nat.prime_three two_ne_zero]

/-- The local table at `2 ^ 3`: the cusp term vanishes at odd exponent while the order-two
correction is positive. -/
theorem martinLocalTerms_two_three : martinLocalTerms 2 3 = ![3 / 8, 0, 1, 0, 0] := by
  ext i
  fin_cases i <;> norm_num [martinLocalTerms_of_prime Nat.prime_two three_ne_zero]

/-! ### The product over the factorization -/

/-- The coordinatewise product `(S, I, A, B, M)` of Martin's local factors over the prime
factorization of `N`. -/
def martinTerms (N : ℕ) : Fin 5 → ℚ :=
  N.factorization.prod martinLocalTerms

/-- Each coordinate of `martinTerms N` is the product of the local factors over the prime
factors of `N`. -/
theorem martinTerms_apply (N : ℕ) (j : Fin 5) :
    martinTerms N j = ∏ p ∈ N.primeFactors, martinLocalTerms p (N.factorization p) j := by
  simp [martinTerms, Finsupp.prod, Finset.prod_apply]

@[simp]
theorem martinTerms_zero : martinTerms 0 = 1 := by
  simp [martinTerms]

@[simp]
theorem martinTerms_one : martinTerms 1 = 1 := by
  simp [martinTerms]

/-- `martinTerms` is multiplicative on coprime arguments. -/
theorem martinTerms_mul {m n : ℕ} (h : m.Coprime n) :
    martinTerms (m * n) = martinTerms m * martinTerms n := by
  simp only [martinTerms]
  rw [Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]

/-- At a prime power, `martinTerms` is the local table. -/
theorem martinTerms_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    martinTerms (p ^ e) = martinLocalTerms p e := by
  rw [martinTerms, hp.factorization_pow, Finsupp.prod_single_index (martinLocalTerms_zero_right p)]

theorem martinTerms_prime {p : ℕ} (hp : p.Prime) : martinTerms p = martinLocalTerms p 1 := by
  simpa using martinTerms_prime_pow hp 1

/-- The Möbius coordinate of `martinTerms N` is the Möbius function, for `N ≠ 0`. -/
theorem martinTerms_apply_four {N : ℕ} (hN : N ≠ 0) : martinTerms N 4 = μ N := by
  rw [ArithmeticFunction.isMultiplicative_moebius.multiplicative_factorization _ hN,
    martinTerms_apply, Finsupp.prod, Int.cast_prod]
  exact prod_congr rfl fun p hp ↦ by
    rw [martinLocalTerms_apply_four (Nat.prime_of_mem_primeFactors hp)]

/-! ### Martin's expression -/

/-- Martin's arithmetic expression `N S / 12 - I / 2 - A / 4 - B / 3 + M` for the dimension of
the weight-two newspace on `Γ₀(N)` with trivial character, where `(S, I, A, B, M)` is
`martinTerms N` (Martin, Theorem 1 at weight two). The value `0` at `N = 0` is a total-function
convention. -/
def martinValue (N : ℕ) : ℚ :=
  if N = 0 then 0 else
    N * martinTerms N 0 / 12 - martinTerms N 1 / 2 - martinTerms N 2 / 4 - martinTerms N 3 / 3 +
      martinTerms N 4

@[simp]
theorem martinValue_zero : martinValue 0 = 0 := by
  simp [martinValue]

theorem martinValue_of_ne_zero {N : ℕ} (hN : N ≠ 0) :
    martinValue N = N * martinTerms N 0 / 12 - martinTerms N 1 / 2 - martinTerms N 2 / 4 -
      martinTerms N 3 / 3 + martinTerms N 4 := by
  simp [martinValue, hN]

/-- At level one all five products are empty, giving `1/12 - 1/2 - 1/4 - 1/3 + 1 = 0`. -/
@[simp]
theorem martinValue_one : martinValue 1 = 0 := by
  rw [martinValue_of_ne_zero one_ne_zero, martinTerms_one]
  norm_num

/-- Martin's expression at a prime level `p`: `(p - 1) / 12 - v₂(p) / 4 - v₃(p) / 3 - 1`. -/
theorem martinValue_prime {p : ℕ} (hp : p.Prime) :
    martinValue p =
      ((p : ℚ) - 1) / 12 - martinLocalTerms p 1 2 / 4 - martinLocalTerms p 1 3 / 3 - 1 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h0 : martinLocalTerms p 1 0 = 1 - 1 / (p : ℚ) := by simp [martinLocalTerms_prime_one hp]
  have h1 : martinLocalTerms p 1 1 = 0 := by simp [martinLocalTerms_prime_one hp]
  have h4 : martinLocalTerms p 1 4 = -1 := by simp [martinLocalTerms_prime_one hp]
  rw [martinValue_of_ne_zero hp.ne_zero, martinTerms_prime hp, h0, h1, h4]
  field_simp
  ring

/-- At a prime `p ≡ 11 mod 12` Martin's expression equals `(p + 1) / 12`, the case of equality in
Martin's bound `12 g⁺(N) ≤ N + 1`. -/
theorem twelve_mul_martinValue_prime_of_mod_twelve_eq_eleven {p : ℕ} (hp : p.Prime)
    (h : p % 12 = 11) : 12 * martinValue p = p + 1 := by
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  have h4 : p % 4 ≠ 1 := by omega
  have h3' : p % 3 ≠ 1 := by omega
  rw [martinValue_prime hp, martinLocalTerms_prime_one hp]
  simp only [Matrix.cons_val, h2, h3, h4, h3', ↓reduceIte]
  ring

/-- Martin's expression takes the value `1` at level `11`. -/
theorem martinValue_eleven : martinValue 11 = 1 := by
  have h := twelve_mul_martinValue_prime_of_mod_twelve_eq_eleven (p := 11) (by norm_num) rfl
  push_cast at h
  linarith

/-- Martin's expression takes the value `3` at level `35`, so that `12 · 3 = 35 + 1`. -/
theorem martinValue_thirtyFive : martinValue 35 = 3 := by
  have h : martinTerms 35 = martinLocalTerms 5 1 * martinLocalTerms 7 1 := by
    rw [show 35 = 5 * 7 by rfl, martinTerms_mul (by norm_num),
      martinTerms_prime (by norm_num), martinTerms_prime (by norm_num)]
  rw [martinValue_of_ne_zero (by norm_num), h]
  norm_num [martinLocalTerms_of_prime (p := 5) (by norm_num) one_ne_zero,
    martinLocalTerms_of_prime (p := 7) (by norm_num) one_ne_zero]

/-- Martin's expression takes the value `1` at level `30`, which has three distinct prime
factors. -/
theorem martinValue_thirty : martinValue 30 = 1 := by
  have h : martinTerms 30 =
      martinLocalTerms 2 1 * martinLocalTerms 3 1 * martinLocalTerms 5 1 := by
    rw [show 30 = 2 * 3 * 5 by rfl, martinTerms_mul (by norm_num), martinTerms_mul (by norm_num),
      martinTerms_prime Nat.prime_two, martinTerms_prime Nat.prime_three,
      martinTerms_prime (by norm_num)]
  rw [martinValue_of_ne_zero (by norm_num), h]
  norm_num [martinLocalTerms_of_prime Nat.prime_two one_ne_zero,
    martinLocalTerms_of_prime Nat.prime_three one_ne_zero,
    martinLocalTerms_of_prime (p := 5) (by norm_num) one_ne_zero]

/-! ### Martin's bound

Write `12 · martinValue N = N S - 6 I - 3 A - 4 B + 12 M`. Since `I ≥ 0`, the gap
`N - 12 · martinValue N` is at least `N (1 - S) - 3 |A| - 4 |B| - 12 M`. The first three terms
form the *slack* of `N`. If `m` and `n` are coprime, then the slack of `m n` is at least `n` times
the slack of `m`, so a factor of nonnegative slack coprime to its cofactor makes the slack of `N`
nonnegative. Such a factor exists unless `N` is `1`, a prime, a product of two distinct primes, or
one of `4`, `9`, `25`; these levels are treated directly. The Möbius term `M` is `0` or `-1` except
at squarefree levels with an even number of prime factors, where the slack is at least `12` once
there are four of them. Equality holds only at `N = 35` and at primes `p ≡ 11 mod 12` (Martin,
Theorem 2).
-/

/-- The local factor `s(p ^ e)` lies in `[0, 1]`. -/
private theorem martinLocalTerms_zero_mem_Icc (p e : ℕ) :
    0 ≤ martinLocalTerms p e 0 ∧ martinLocalTerms p e 0 ≤ 1 := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  by_cases hp : p.Prime
  swap
  · simp [martinLocalTerms_of_not_prime hp he]
  rw [martinLocalTerms_of_prime hp he]
  simp only [Matrix.cons_val_zero]
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hsq : 1 / (p : ℚ) ^ 2 = (1 / (p : ℚ)) ^ 2 := by rw [one_div_pow]
  have hx : 1 / (p : ℚ) * p = 1 := one_div_mul_cancel (by positivity)
  rw [hsq]
  generalize 1 / (p : ℚ) = x at hx ⊢
  have hx0 : 0 < x := by nlinarith
  have hx1 : x ≤ 1 / 2 := by nlinarith
  split_ifs <;> constructor <;> nlinarith [mul_pos hx0 hx0]

/-- The local cusp factor `v∞(p ^ e)` is nonnegative. -/
private theorem martinLocalTerms_one_nonneg (p e : ℕ) : 0 ≤ martinLocalTerms p e 1 := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  by_cases hp : p.Prime
  swap
  · simp [martinLocalTerms_of_not_prime hp he]
  rw [martinLocalTerms_of_prime hp he]
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  split_ifs
  · rfl
  · linarith
  · positivity

/-- The order-two and order-three local corrections have absolute value at most `2`. -/
private theorem abs_martinLocalTerms_le_two (p e : ℕ) :
    |martinLocalTerms p e 2| ≤ 2 ∧ |martinLocalTerms p e 3| ≤ 2 := by
  rcases eq_or_ne e 0 with rfl | he
  · norm_num
  by_cases hp : p.Prime
  swap
  · simp [martinLocalTerms_of_not_prime hp he]
  rw [martinLocalTerms_of_prime hp he]
  simp only [Matrix.cons_val]
  constructor <;> split_ifs <;> norm_num

/-- `S` is nonnegative. -/
private theorem martinTerms_zero_nonneg (N : ℕ) : 0 ≤ martinTerms N 0 := by
  rw [martinTerms_apply]
  exact prod_nonneg fun _ _ ↦ (martinLocalTerms_zero_mem_Icc _ _).1

/-- `S` is at most `1`. -/
private theorem martinTerms_zero_le_one (N : ℕ) : martinTerms N 0 ≤ 1 := by
  rw [martinTerms_apply]
  exact prod_le_one₀ (fun _ _ ↦ (martinLocalTerms_zero_mem_Icc _ _).1)
    fun _ _ ↦ (martinLocalTerms_zero_mem_Icc _ _).2

/-- `I` is nonnegative. -/
private theorem martinTerms_one_nonneg (N : ℕ) : 0 ≤ martinTerms N 1 := by
  rw [martinTerms_apply]
  exact prod_nonneg fun _ _ ↦ martinLocalTerms_one_nonneg _ _

/-- A coordinate whose local factors are bounded by `2` has absolute value at most `N`. -/
private theorem abs_martinTerms_le {N : ℕ} (hN : N ≠ 0) {j : Fin 5}
    (hj : ∀ p e, |martinLocalTerms p e j| ≤ 2) : |martinTerms N j| ≤ N := by
  rw [martinTerms_apply, abs_prod]
  calc ∏ p ∈ N.primeFactors, |martinLocalTerms p (N.factorization p) j|
      ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) ^ N.factorization p) := by
        refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p hp ↦ ?_
        have hp' := Nat.prime_of_mem_primeFactors hp
        have he : N.factorization p ≠ 0 :=
          (hp'.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp)).ne'
        have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp'.two_le
        exact (hj _ _).trans (h2.trans (le_self_pow₀ (by linarith) he))
    _ = N := by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hN).symm

/-- The quantity `N (1 - S) - 3 |A| - 4 |B|`. -/
private def martinSlack (N : ℕ) : ℚ :=
  N * (1 - martinTerms N 0) - 3 * |martinTerms N 2| - 4 * |martinTerms N 3|

/-- The gap `N - 12 · martinValue N` is at least the slack minus `12 M`. -/
private theorem martinSlack_sub_le {N : ℕ} (hN : N ≠ 0) :
    martinSlack N - 12 * martinTerms N 4 ≤ N - 12 * martinValue N := by
  rw [martinValue_of_ne_zero hN, martinSlack]
  linarith [martinTerms_one_nonneg N, neg_abs_le (martinTerms N 2), neg_abs_le (martinTerms N 3)]

/-- The slack of a product of coprime factors. -/
private theorem martinSlack_mul {m n : ℕ} (h : m.Coprime n) :
    martinSlack (m * n) = n * (m * (1 - martinTerms m 0)) +
      m * martinTerms m 0 * (n * (1 - martinTerms n 0)) -
      3 * |martinTerms m 2| * |martinTerms n 2| - 4 * |martinTerms m 3| * |martinTerms n 3| := by
  simp only [martinSlack, martinTerms_mul h, Pi.mul_apply, abs_mul]
  push_cast
  ring

/-- For coprime `m` and `n`, the slack of `m n` is at least `n` times the slack of `m`. -/
private theorem mul_martinSlack_le {m n : ℕ} (h : m.Coprime n) (hn : n ≠ 0) :
    n * martinSlack m ≤ martinSlack (m * n) := by
  rw [martinSlack_mul h, martinSlack]
  have hA := abs_martinTerms_le hn fun p e ↦ (abs_martinLocalTerms_le_two p e).1
  have hB := abs_martinTerms_le hn fun p e ↦ (abs_martinLocalTerms_le_two p e).2
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (martinTerms_zero_nonneg m))
      (mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (sub_nonneg.2 (martinTerms_zero_le_one n))),
    mul_nonneg (abs_nonneg (martinTerms m 2)) (sub_nonneg.2 hA),
    mul_nonneg (abs_nonneg (martinTerms m 3)) (sub_nonneg.2 hB)]

/-- A prime power `p ^ e` with `e ≥ 2` has nonnegative slack, except `4`, `9` and `25`. -/
private theorem martinSlack_prime_pow_nonneg {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (h : e = 2 → 7 ≤ p) : 0 ≤ martinSlack (p ^ e) := by
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  rw [martinSlack, martinTerms_prime_pow hp, martinLocalTerms_of_prime hp (by omega)]
  simp only [Matrix.cons_val, show e ≠ 1 by omega, false_or, ite_false]
  push_cast
  rcases eq_or_ne e 2 with rfl | he2
  · have h7 : (7 : ℚ) ≤ p := by exact_mod_cast h rfl
    have hδ : (p : ℚ) ^ 2 * (1 - (1 - 1 / p - 1 / p ^ 2)) = p + 1 := by field_simp; ring
    simp only [ite_true, hδ]
    have : |(if p = 2 then (-1 : ℚ) else if p % 4 = 1 then -1 else 1)| ≤ 1 := by
      split_ifs <;> norm_num
    have : |(if p = 3 then (-1 : ℚ) else if p % 3 = 1 then -1 else 1)| ≤ 1 := by
      split_ifs <;> norm_num
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
    have hδ : (p : ℚ) ^ (k + 3) * (1 - (1 - 1 / p) * (1 - 1 / p ^ 2)) =
        p ^ k * (p ^ 2 + p - 1) := by field_simp; ring
    have hk : (1 : ℚ) ≤ p ^ k := one_le_pow₀ (by linarith)
    simp only [he2, ite_false, ite_self, hδ]
    have : 3 * |(if p = 2 then (if k + 3 = 3 then (1 : ℚ) else 0) else 0)| +
        4 * |(if p = 3 then (if k + 3 = 3 then (1 : ℚ) else 0) else 0)| ≤ 4 := by
      by_cases h2 : p = 2
      · simp only [h2, show (2 : ℕ) ≠ 3 by decide, ite_true, ite_false, abs_zero]
        split_ifs <;> norm_num
      · simp only [h2, ite_false, abs_zero]
        split_ifs <;> norm_num
    nlinarith

private theorem martinLocalTerms_prime_one_zero {p : ℕ} (hp : p.Prime) :
    martinLocalTerms p 1 0 = 1 - 1 / (p : ℚ) := by
  simp [martinLocalTerms_prime_one hp]

private theorem martinLocalTerms_prime_one_four {p : ℕ} (hp : p.Prime) :
    martinLocalTerms p 1 4 = -1 := by
  simp [martinLocalTerms_prime_one hp]

/-- `martinTerms` at a product of three distinct primes. -/
private theorem martinTerms_mul_mul {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    martinTerms (p * q * r) =
      martinLocalTerms p 1 * martinLocalTerms q 1 * martinLocalTerms r 1 := by
  rw [martinTerms_mul (Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 hpr)
      ((Nat.coprime_primes hq hr).2 hqr)), martinTerms_mul ((Nat.coprime_primes hp hq).2 hpq),
    martinTerms_prime hp, martinTerms_prime hq, martinTerms_prime hr]

/-- At a product of three distinct primes the slack is
`p q + q r + r p - p - q - r + 1 - 3 |A| - 4 |B|`. -/
private theorem martinSlack_mul_mul {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    martinSlack (p * q * r) = p * q + q * r + r * p - p - q - r + 1 -
      3 * (|martinLocalTerms p 1 2| * |martinLocalTerms q 1 2| * |martinLocalTerms r 1 2|) -
      4 * (|martinLocalTerms p 1 3| * |martinLocalTerms q 1 3| * |martinLocalTerms r 1 3|) := by
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  rw [martinSlack, martinTerms_mul_mul hp hq hr hpq hpr hqr]
  simp only [Pi.mul_apply, abs_mul, martinLocalTerms_prime_one_zero hp,
    martinLocalTerms_prime_one_zero hq, martinLocalTerms_prime_one_zero hr]
  push_cast
  field_simp
  ring

private theorem seven_le_of_five_lt {r : ℕ} (hr : r.Prime) (h : 5 < r) : (7 : ℚ) ≤ r := by
  have : r ≠ 6 := by rintro rfl; norm_num at hr
  exact_mod_cast (show 7 ≤ r by omega)

private theorem abs_martinLocalTerms_two_one_two : |martinLocalTerms 2 1 2| = 1 := by
  simp [martinLocalTerms_prime_one Nat.prime_two]

private theorem abs_martinLocalTerms_two_one_three : |martinLocalTerms 2 1 3| = 2 := by
  simp [martinLocalTerms_prime_one Nat.prime_two]

private theorem abs_martinLocalTerms_three_one_two : |martinLocalTerms 3 1 2| = 2 := by
  simp [martinLocalTerms_prime_one Nat.prime_three]

private theorem abs_martinLocalTerms_three_one_three : |martinLocalTerms 3 1 3| = 1 := by
  simp [martinLocalTerms_prime_one Nat.prime_three]

private theorem abs_martinLocalTerms_five_one_two : |martinLocalTerms 5 1 2| = 0 := by
  simp [martinLocalTerms_prime_one (p := 5) (by norm_num)]

private theorem abs_martinLocalTerms_five_one_three : |martinLocalTerms 5 1 3| = 2 := by
  simp [martinLocalTerms_prime_one (p := 5) (by norm_num)]

/-- The slack at `2 q r` is at least `2`, for primes `2 < q < r`. -/
private theorem two_le_martinSlack_two_mul_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h2q : 2 < q) (hqr : q < r) : 2 ≤ martinSlack (2 * q * r) := by
  rw [martinSlack_mul_mul Nat.prime_two hq hr (by omega) (by omega) hqr.ne]
  have hr' : (r : ℚ) ≥ q + 1 := by exact_mod_cast hqr
  have haq := (abs_martinLocalTerms_le_two q 1).1
  have hbq := (abs_martinLocalTerms_le_two q 1).2
  have h0 := abs_nonneg (martinLocalTerms r 1 2)
  have h0' := abs_nonneg (martinLocalTerms r 1 3)
  rw [abs_martinLocalTerms_two_one_two, abs_martinLocalTerms_two_one_three]
  push_cast
  rcases eq_or_lt_of_le (show 3 ≤ q by omega) with rfl | hq3
  · -- `q = 3`; at `r = 5` the order-two correction vanishes
    rw [abs_martinLocalTerms_three_one_two, abs_martinLocalTerms_three_one_three]
    push_cast
    rcases eq_or_lt_of_le (hr.five_le_of_ne_two_of_ne_three (by omega) (by omega)) with
      rfl | hr5
    · rw [abs_martinLocalTerms_five_one_two, abs_martinLocalTerms_five_one_three]
      norm_num
    · have := seven_le_of_five_lt hr hr5
      nlinarith [(abs_martinLocalTerms_le_two r 1).1, (abs_martinLocalTerms_le_two r 1).2]
  · have hq5n := hq.five_le_of_ne_two_of_ne_three (by omega) (by omega)
    have hq5 : (5 : ℚ) ≤ q := by exact_mod_cast hq5n
    have := seven_le_of_five_lt hr (by omega)
    nlinarith [mul_le_mul haq (abs_martinLocalTerms_le_two r 1).1 h0 (by norm_num),
      mul_le_mul hbq (abs_martinLocalTerms_le_two r 1).2 h0' (by norm_num)]

/-- The slack at `p q r` is at least `2`, for primes `p < q < r`. -/
private theorem martinSlack_three_primes_of_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) : 2 ≤ martinSlack (p * q * r) := by
  have hq' : (q : ℚ) ≥ p + 1 := by exact_mod_cast hpq
  have hr' : (r : ℚ) ≥ q + 1 := by exact_mod_cast hqr
  have h0 := abs_nonneg (martinLocalTerms r 1 2)
  have h0' := abs_nonneg (martinLocalTerms r 1 3)
  have haq := (abs_martinLocalTerms_le_two q 1).1
  have hbq := (abs_martinLocalTerms_le_two q 1).2
  have har := (abs_martinLocalTerms_le_two r 1).1
  have hbr := (abs_martinLocalTerms_le_two r 1).2
  rcases lt_or_ge p 5 with hp5 | hp5
  · interval_cases p <;> norm_num at hp
    · exact two_le_martinSlack_two_mul_mul hq hr hpq hqr
    · -- `p = 3`
      rw [martinSlack_mul_mul Nat.prime_three hq hr hpq.ne (by omega) hqr.ne]
      have hq5 : (5 : ℚ) ≤ q := by
        exact_mod_cast hq.five_le_of_ne_two_of_ne_three (by omega) (by omega)
      rw [abs_martinLocalTerms_three_one_two, abs_martinLocalTerms_three_one_three]
      push_cast
      nlinarith [mul_le_mul haq har h0 (by norm_num), mul_le_mul hbq hbr h0' (by norm_num)]
  · -- all three primes are at least `5`, and each local factor is at most `2`
    rw [martinSlack_mul_mul hp hq hr hpq.ne (by omega) hqr.ne]
    have hp5' : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    have hA := mul_le_mul (mul_le_mul (abs_martinLocalTerms_le_two p 1).1 haq (abs_nonneg _)
      (by norm_num)) har h0 (by norm_num)
    have hB := mul_le_mul (mul_le_mul (abs_martinLocalTerms_le_two p 1).2 hbq (abs_nonneg _)
      (by norm_num)) hbr h0' (by norm_num)
    nlinarith

/-- A product of three distinct primes has slack at least `2`. -/
private theorem martinSlack_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : 2 ≤ martinSlack (p * q * r) := by
  rcases hpq.lt_or_gt with h₁ | h₁ <;> rcases hpr.lt_or_gt with h₂ | h₂ <;>
    rcases hqr.lt_or_gt with h₃ | h₃
  · exact martinSlack_three_primes_of_lt hp hq hr h₁ h₃
  · simpa only [mul_right_comm] using martinSlack_three_primes_of_lt hp hr hq h₂ h₃
  · omega
  · simpa only [mul_comm, mul_left_comm] using martinSlack_three_primes_of_lt hr hp hq h₂ h₁
  · simpa only [mul_comm, mul_left_comm] using martinSlack_three_primes_of_lt hq hp hr h₁ h₂
  · omega
  · simpa only [mul_comm, mul_left_comm] using martinSlack_three_primes_of_lt hq hr hp h₃ h₂
  · simpa only [mul_comm, mul_left_comm] using martinSlack_three_primes_of_lt hr hq hp h₃ h₁

private theorem martinTerms_sq_two : martinTerms (2 ^ 2) = ![1 / 4, 0, -1, 1, 0] := by
  rw [martinTerms_prime_pow Nat.prime_two, martinLocalTerms_two_two]

private theorem martinTerms_sq_three : martinTerms (3 ^ 2) = ![5 / 9, 1, 1, -1, 0] := by
  rw [martinTerms_prime_pow Nat.prime_three, martinLocalTerms_three_two]

private theorem martinTerms_sq_five : martinTerms (5 ^ 2) = ![19 / 25, 3, -1, 1, 0] := by
  rw [martinTerms_prime_pow (by norm_num)]
  ext i
  fin_cases i <;> norm_num [martinLocalTerms_of_prime (p := 5) (by norm_num) two_ne_zero]

/-- For `p ∈ {2, 3, 5}` and a power `q ^ b` of another prime, `p ^ 2 q ^ b` has nonnegative
slack. -/
private theorem martinSlack_sq_mul_prime_pow {p q b : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hq : q.Prime) (hpq : p ≠ q) (hb : b ≠ 0) : 0 ≤ martinSlack (p ^ 2 * q ^ b) := by
  have hp' : p.Prime := by rcases hp with rfl | rfl | rfl <;> norm_num
  rw [martinSlack_mul (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp' hq).2 hpq))]
  have hn0 := martinTerms_zero_nonneg (q ^ b)
  have hn1 := martinTerms_zero_le_one (q ^ b)
  have hA : |martinTerms (q ^ b) 2| ≤ 2 := by
    rw [martinTerms_prime_pow hq]; exact (abs_martinLocalTerms_le_two _ _).1
  have hB : |martinTerms (q ^ b) 3| ≤ 2 := by
    rw [martinTerms_prime_pow hq]; exact (abs_martinLocalTerms_le_two _ _).2
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hqb : (q : ℚ) ≤ q ^ b := le_self_pow₀ (by linarith) hb
  by_cases h5 : 5 ≤ q ^ b
  · have h5' : (5 : ℚ) ≤ (q : ℚ) ^ b := by exact_mod_cast h5
    rcases hp with rfl | rfl | rfl <;>
      simp only [martinTerms_sq_two, martinTerms_sq_three, martinTerms_sq_five] <;> push_cast <;>
      norm_num <;> nlinarith
  · -- the remaining prime powers `q ^ b ≤ 4` are `2`, `3` and `4`
    have hb1 : b = 1 ∨ (q = 2 ∧ b = 2) := by
      rcases eq_or_ne b 1 with h | h
      · exact .inl h
      · have : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right hq.pos (by omega)
        have : q ≤ 2 := by nlinarith
        have hq2 : q = 2 := le_antisymm this hq.two_le
        subst hq2
        have : b < 3 := by
          by_contra! h3
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h3
          omega
        exact .inr ⟨rfl, by omega⟩
    rcases hb1 with rfl | ⟨rfl, rfl⟩
    · have hq4 : q < 5 := by simpa using h5
      obtain rfl | rfl : q = 2 ∨ q = 3 := by
        by_contra! h
        have := hq.five_le_of_ne_two_of_ne_three h.1 h.2
        omega
      all_goals
        rw [pow_one, martinTerms_prime hq, martinLocalTerms_prime_one hq]
        rcases hp with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hpq
          | simp only [martinTerms_sq_two, martinTerms_sq_three, martinTerms_sq_five]; norm_num
    · rcases hp with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | simp only [martinTerms_sq_two, martinTerms_sq_three, martinTerms_sq_five]; push_cast
          nlinarith

/-- Martin's expression vanishes at `4`, `9` and `25`. -/
private theorem martinValue_sq {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5) : martinValue (p ^ 2) = 0 := by
  rw [martinValue_of_ne_zero (by rcases hp with rfl | rfl | rfl <;> norm_num)]
  rcases hp with rfl | rfl | rfl <;>
    simp only [martinTerms_sq_two, martinTerms_sq_three, martinTerms_sq_five] <;> norm_num

/-- Martin's bound at a prime level, with equality only at primes `p ≡ 11 mod 12`. -/
private theorem twelve_mul_martinValue_prime_le {p : ℕ} (hp : p.Prime) :
    12 * martinValue p ≤ p + 1 ∧ (12 * martinValue p = p + 1 → p % 12 = 11) := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  rw [martinValue_prime hp, martinLocalTerms_prime_one hp]
  simp only [Matrix.cons_val]
  split_ifs <;> refine ⟨by linarith, fun h ↦ ?_⟩ <;> first | omega | (exfalso; linarith)

private theorem martinLocalTerms_prime_one_one {p : ℕ} (hp : p.Prime) :
    martinLocalTerms p 1 1 = 0 := by
  simp [martinLocalTerms_prime_one hp]

private theorem martinLocalTerms_prime_one_two_nonpos {p : ℕ} (hp : p.Prime) :
    martinLocalTerms p 1 2 ≤ 0 := by
  rw [martinLocalTerms_prime_one hp]
  simp only [Matrix.cons_val]
  split_ifs <;> norm_num

private theorem martinLocalTerms_prime_one_three_nonpos {p : ℕ} (hp : p.Prime) :
    martinLocalTerms p 1 3 ≤ 0 := by
  rw [martinLocalTerms_prime_one hp]
  simp only [Matrix.cons_val]
  split_ifs <;> norm_num

/-- Martin's bound at a product of two distinct primes, with equality only at `35`. -/
private theorem twelve_mul_martinValue_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) :
    12 * martinValue (p * q) ≤ p * q + 1 ∧ (12 * martinValue (p * q) = p * q + 1 → p * q = 35) := by
  have key : ((p * q : ℕ) : ℚ) + 1 - 12 * martinValue (p * q) = p + q - 12 +
      3 * (martinLocalTerms p 1 2 * martinLocalTerms q 1 2) +
      4 * (martinLocalTerms p 1 3 * martinLocalTerms q 1 3) := by
    have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rw [martinValue_of_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero),
      martinTerms_mul ((Nat.coprime_primes hp hq).2 hpq.ne), martinTerms_prime hp,
      martinTerms_prime hq]
    simp only [Pi.mul_apply, martinLocalTerms_prime_one_zero hp, martinLocalTerms_prime_one_zero hq,
      martinLocalTerms_prime_one_one hp, martinLocalTerms_prime_one_four hp,
      martinLocalTerms_prime_one_four hq]
    push_cast
    field_simp
    ring
  have hA := mul_nonneg_of_nonpos_of_nonpos (martinLocalTerms_prime_one_two_nonpos hp)
    (martinLocalTerms_prime_one_two_nonpos hq)
  have hB := mul_nonneg_of_nonpos_of_nonpos (martinLocalTerms_prime_one_three_nonpos hp)
    (martinLocalTerms_prime_one_three_nonpos hq)
  push_cast at key ⊢
  rcases le_or_gt 13 (p + q) with h | h
  · have h' : (13 : ℚ) ≤ p + q := by exact_mod_cast h
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · -- the six pairs of primes with `p + q ≤ 12`; only `(5, 7)` attains equality
    have := hp.two_le
    have hp5 : p < 6 := by omega
    have hq11 : q < 11 := by omega
    have hcases : p = 2 ∧ q = 3 ∨ p = 2 ∧ q = 5 ∨ p = 2 ∧ q = 7 ∨ p = 3 ∧ q = 5 ∨
        p = 3 ∧ q = 7 ∨ p = 5 ∧ q = 7 := by
      interval_cases p <;> interval_cases q <;> revert hp hq h <;> decide
    rw [martinLocalTerms_prime_one hp, martinLocalTerms_prime_one hq] at key
    generalize martinValue (p * q) = g at key ⊢
    rcases hcases with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at key ⊢ <;> first | linarith | exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- At a level that is not squarefree, `12 · martinValue N ≤ N`. -/
private theorem twelve_mul_martinValue_le_self_of_not_squarefree {N : ℕ} (hN : N ≠ 0)
    (hsq : ¬ Squarefree N) : 12 * martinValue N ≤ N := by
  have hμ : martinTerms N 4 = 0 := by
    rw [martinTerms_apply_four hN, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,
      Int.cast_zero]
  have hslack := martinSlack_sub_le hN
  rw [hμ, mul_zero, sub_zero] at hslack
  obtain ⟨p, hpN, ha⟩ : ∃ p ∈ N.primeFactors, 2 ≤ N.factorization p := by
    rw [Nat.squarefree_iff_factorization_le_one hN] at hsq
    push Not at hsq
    obtain ⟨p, hp⟩ := hsq
    exact ⟨p, by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega), hp⟩
  have hp := Nat.prime_of_mem_primeFactors hpN
  have hN₁ := Nat.ordProj_mul_ordCompl_eq_self N p
  set a := N.factorization p
  set N₁ := N / p ^ a
  have hcop : (p ^ a).Coprime N₁ := (Nat.coprime_ordCompl hp hN).pow_left a
  have hN₁0 : N₁ ≠ 0 := by rintro h; rw [h, mul_zero] at hN₁; exact hN hN₁.symm
  by_cases hgood : a = 2 → 7 ≤ p
  · have := (mul_nonneg (Nat.cast_nonneg N₁) (martinSlack_prime_pow_nonneg hp ha hgood)).trans
      (mul_martinSlack_le hcop hN₁0)
    rw [hN₁] at this
    linarith
  push Not at hgood
  obtain ⟨ha2, hp7⟩ := hgood
  have hp' : p = 2 ∨ p = 3 ∨ p = 5 := by
    have := hp.two_le
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases eq_or_ne N₁ 1 with h1 | h1
  · rw [← hN₁, h1, mul_one, ha2, martinValue_sq hp']
    simp
  -- `N = p ^ 2 * q ^ b * N₂` with `q ≠ p` a prime and `N₂` coprime to `p q`
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd h1
  have hpq : p ≠ q := by
    rintro rfl
    exact hp.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.coprime_ordCompl hp hN) hqN)
  have hN₂ := Nat.ordProj_mul_ordCompl_eq_self N₁ q
  set b := N₁.factorization q
  set N₂ := N₁ / q ^ b
  have hb : b ≠ 0 := (hq.factorization_pos_of_dvd hN₁0 hqN).ne'
  have hN₂0 : N₂ ≠ 0 := by rintro h; rw [h, mul_zero] at hN₂; exact hN₁0 hN₂.symm
  have hcop₂ : (p ^ 2 * q ^ b).Coprime N₂ :=
    Nat.Coprime.mul_left (ha2 ▸ hcop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.ordProj_dvd N₁ q)))
      ((Nat.coprime_ordCompl hq hN₁0).pow_left b)
  have := (mul_nonneg (Nat.cast_nonneg N₂)
    (martinSlack_sq_mul_prime_pow hp' hq hpq hb)).trans (mul_martinSlack_le hcop₂ hN₂0)
  rw [mul_assoc, hN₂, ← ha2, hN₁] at this
  linarith


/-- At a product of three distinct primes, `12 · martinValue N ≤ N`. -/
private theorem twelve_mul_martinValue_le_self_of_card_eq_three {N : ℕ} (hsq : Squarefree N)
    (h3 : #N.primeFactors = 3) : 12 * martinValue N ≤ N := by
  have hslack := martinSlack_sub_le hsq.ne_zero
  obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := card_eq_three.1 h3
  have hp := Nat.prime_of_mem_primeFactors (hs ▸ mem_insert_self p {q, r})
  have hq := Nat.prime_of_mem_primeFactors (hs ▸ by simp : q ∈ N.primeFactors)
  have hr := Nat.prime_of_mem_primeFactors (hs ▸ by simp : r ∈ N.primeFactors)
  have hNpqr : N = p * q * r := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hs, prod_insert (by simp [hpq, hpr]),
      prod_pair hqr, mul_assoc]
  -- the Möbius coordinate is `-1`
  have hμ : martinTerms N 4 = -1 := by
    rw [hNpqr, martinTerms_mul_mul hp hq hr hpq hpr hqr]
    simp [martinLocalTerms_prime_one_four, hp, hq, hr]
  have := martinSlack_three_primes hp hq hr hpq hpr hqr
  rw [← hNpqr] at this
  linarith

/-- At a squarefree level with at least four prime factors, `12 · martinValue N ≤ N`. -/
private theorem twelve_mul_martinValue_le_self_of_four_le_card {N : ℕ} (hsq : Squarefree N)
    (h4 : 4 ≤ #N.primeFactors) : 12 * martinValue N ≤ N := by
  have hN := hsq.ne_zero
  -- one prime factor `r₀ ≥ 7` lies outside a triple `p q r` of the others
  obtain ⟨r₀, hr₀N, hr₀⟩ : ∃ r₀ ∈ N.primeFactors, 7 ≤ r₀ := by
    by_contra! h
    have : N.primeFactors ⊆ {2, 3, 5} := fun x hx ↦ by
      have hx' := Nat.prime_of_mem_primeFactors hx
      have := h x hx
      have := hx'.two_le
      interval_cases x <;> first | decide | (norm_num at hx')
    have := card_le_card this
    simp at this
    omega
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :=
    two_lt_card.1 (show 2 < #(N.primeFactors.erase r₀) by rw [card_erase_of_mem hr₀N]; omega)
  simp only [mem_erase] at hp hq hr
  have hp' := Nat.prime_of_mem_primeFactors hp.2
  have hq' := Nat.prime_of_mem_primeFactors hq.2
  have hr' := Nat.prime_of_mem_primeFactors hr.2
  have hr₀' := Nat.prime_of_mem_primeFactors hr₀N
  -- `N = (p q r) n` with `r₀ ∣ n`, so `n ≥ 7`
  have hM : p * q * r ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.mul_left ((Nat.coprime_primes hp' hr').2 hpr)
        ((Nat.coprime_primes hq' hr').2 hqr))
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp' hq').2 hpq)
        (Nat.dvd_of_mem_primeFactors hp.2) (Nat.dvd_of_mem_primeFactors hq.2))
      (Nat.dvd_of_mem_primeFactors hr.2)
  have hNMn := Nat.mul_div_cancel' hM
  set n := N / (p * q * r)
  have hcop : (p * q * r).Coprime n := Nat.coprime_of_squarefree_mul (hNMn ▸ hsq)
  have hn0 : n ≠ 0 := by rintro h; rw [h, mul_zero] at hNMn; exact hN hNMn.symm
  have hr₀M : r₀.Coprime (p * q * r) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right ((Nat.coprime_primes hr₀' hp').2 (Ne.symm hp.1))
        ((Nat.coprime_primes hr₀' hq').2 (Ne.symm hq.1)))
      ((Nat.coprime_primes hr₀' hr').2 (Ne.symm hr.1))
  have hr₀n : r₀ ∣ n := hr₀M.dvd_of_dvd_mul_left (hNMn ▸ Nat.dvd_of_mem_primeFactors hr₀N)
  have hn7 : (7 : ℚ) ≤ n := by
    exact_mod_cast hr₀.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hr₀n)
  have hF := mul_martinSlack_le hcop hn0
  rw [hNMn] at hF
  have hμ : martinTerms N 4 ≤ 1 := by
    rw [martinTerms_apply_four hN]
    exact_mod_cast (abs_le.1 ArithmeticFunction.abs_moebius_le_one).2
  nlinarith [martinSlack_sub_le hN, martinSlack_three_primes hp' hq' hr' hpq hpr hqr]

/-- Martin's bound together with the forward direction of its equality case. -/
private theorem twelve_mul_martinValue_le_and (N : ℕ) :
    12 * martinValue N ≤ N + 1 ∧
      (12 * martinValue N = N + 1 → N = 35 ∨ (N.Prime ∧ N % 12 = 11)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · norm_num
  have strict (h : 12 * martinValue N ≤ N) : 12 * martinValue N ≤ N + 1 ∧
      (12 * martinValue N = N + 1 → N = 35 ∨ (N.Prime ∧ N % 12 = 11)) :=
    ⟨by linarith, fun h' ↦ by linarith⟩
  by_cases hsq : Squarefree N
  swap
  · exact strict (twelve_mul_martinValue_le_self_of_not_squarefree hN hsq)
  rcases lt_or_ge #N.primeFactors 4 with h4 | h4
  swap
  · exact strict (twelve_mul_martinValue_le_self_of_four_le_card hsq h4)
  interval_cases hc : #N.primeFactors
  · obtain rfl : N = 1 := by simpa [hN] using card_eq_zero.1 hc
    norm_num
  · obtain ⟨p, hs⟩ := card_eq_one.1 hc
    have hNp : N = p := by rw [← Nat.prod_primeFactors_of_squarefree hsq, hs, prod_singleton]
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hs ▸ mem_singleton_self p)
    subst hNp
    exact (twelve_mul_martinValue_prime_le hp).imp_right fun h h' ↦ .inr ⟨hp, h h'⟩
  · obtain ⟨p, q, hpq, hp, hq, rfl⟩ :=
      (Nat.squarefree_and_primeFactors_card_eq_two_iff N).1 ⟨hsq, hc⟩
    have := twelve_mul_martinValue_mul_primes hp hq hpq
    push_cast
    exact this.imp_right fun h h' ↦ Or.inl (h h')
  · exact strict (twelve_mul_martinValue_le_self_of_card_eq_three hsq hc)

/-- **Martin's bound for the arithmetic expression**: `12 · martinValue N ≤ N + 1` for every
level `N`. -/
theorem twelve_mul_martinValue_le (N : ℕ) : 12 * martinValue N ≤ N + 1 :=
  (twelve_mul_martinValue_le_and N).1

/-- **The equality case of Martin's bound**: `12 · martinValue N = N + 1` exactly when `N = 35`
or `N` is a prime congruent to `11` modulo `12`. -/
theorem twelve_mul_martinValue_eq_add_one_iff {N : ℕ} :
    12 * martinValue N = N + 1 ↔ N = 35 ∨ (N.Prime ∧ N % 12 = 11) := by
  refine ⟨(twelve_mul_martinValue_le_and N).2, ?_⟩
  rintro (rfl | ⟨hp, h⟩)
  · rw [martinValue_thirtyFive]
    norm_num
  · exact twelve_mul_martinValue_prime_of_mod_twelve_eq_eleven hp h

end TauCeti
