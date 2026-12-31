/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.Wilson

/-!
# The `p`-free factorial

For natural numbers `p` and `N`, the *`p`-free factorial* `f_p(N)` is the product of the integers
`1 ≤ i ≤ N` not divisible by `p`. It satisfies

`N! = p ^ ⌊N / p⌋ * ⌊N / p⌋! * f_p(N)`

for every `p`, because the multiples of `p` up to `N` are `p, 2 p, …, ⌊N / p⌋ p`. For a prime `p`
it is prime to `p`, and `f_p(p) = (p - 1)!`, which is `-1` modulo `p` by Wilson's theorem.

The `p`-free factorial is not the prime-to-`p` part of `N!`: that also removes the powers of `p`
from `⌊N / p⌋!`. For example `f_2(6) = 15`, while `6! = 2 ^ 4 * 45`.

## Main definitions

* `Nat.pFreeFactorial p N`: the product of the `1 ≤ i ≤ N` with `¬p ∣ i`.

## Main results

* `Nat.pFreeFactorial_succ`: the recursion in `N`, with its two cases
  `Nat.pFreeFactorial_succ_of_dvd` and `Nat.pFreeFactorial_succ_of_not_dvd`.
* `Nat.factorial_eq_pow_mul_factorial_mul_pFreeFactorial`:
  `N ! = p ^ (N / p) * (N / p)! * pFreeFactorial p N`.
* `Nat.factorial_mul_eq_pow_mul_factorial_mul_pFreeFactorial`: for `p ≠ 0`,
  `(k * p)! = p ^ k * k ! * pFreeFactorial p (k * p)`.
* `Nat.Prime.coprime_pFreeFactorial`: for a prime `p`, `p` is coprime to `pFreeFactorial p N`.
* `Nat.pFreeFactorial_self`: `pFreeFactorial p p = (p - 1)!`.
* `ZMod.natCast_pFreeFactorial_self`: for a prime `p`, `pFreeFactorial p p = -1` in `ZMod p`.
* `Nat.pFreeFactorial_add`: `f_p(M + K)` is `f_p(M)` times the product of the `M + j` with
  `1 ≤ j ≤ K` and `¬p ∣ M + j`; `Nat.pFreeFactorial_add_of_dvd`: for `p ∣ M` the condition is
  `¬p ∣ j`.
* `Nat.pFreeFactorial_two_two_mul`: `f_2(2 * M)` is the product `1 · 3 ⋯ (2 * M - 1)` of the
  first `M` odd numbers.

## References

* W. Luo and S. Zhu, *Integrality of the LMOV invariants for framed unknot*, §3, equation (10),
  p. 6 (arXiv:2106.02882v1).
* H. Yu, *Comptage des systèmes locaux ℓ-adiques sur une courbe*, §7.2.2, p. 71 (arXiv v5).
-/

public section

open Finset
open scoped Nat

namespace Nat

variable {p N : ℕ}

/-- The `p`-free factorial `f_p(N)`: the product of the integers `1 ≤ i ≤ N` not divisible by
`p`. -/
def pFreeFactorial (p N : ℕ) : ℕ :=
  ∏ i ∈ (Icc 1 N).filter (fun i ↦ ¬p ∣ i), i

/-- The defining product of the `p`-free factorial. -/
theorem pFreeFactorial_def (p N : ℕ) :
    pFreeFactorial p N = ∏ i ∈ (Icc 1 N).filter (fun i ↦ ¬p ∣ i), i :=
  (rfl)

/-- `f_p(0) = 1`, an empty product. -/
@[simp]
theorem pFreeFactorial_zero_right (p : ℕ) : pFreeFactorial p 0 = 1 := by
  simp [pFreeFactorial_def]

/-- The recursion of the `p`-free factorial: the factor `N + 1` is included exactly when `p`
does not divide it. -/
theorem pFreeFactorial_succ (p N : ℕ) :
    pFreeFactorial p (N + 1) = pFreeFactorial p N * if p ∣ N + 1 then 1 else N + 1 := by
  rw [pFreeFactorial_def, pFreeFactorial_def, prod_filter, prod_filter,
    prod_Icc_succ_top (Nat.le_add_left 1 N)]
  split_ifs <;> simp

/-- If `p` divides `N + 1`, the factor `N + 1` is omitted: `f_p(N + 1) = f_p(N)`. -/
theorem pFreeFactorial_succ_of_dvd (h : p ∣ N + 1) :
    pFreeFactorial p (N + 1) = pFreeFactorial p N := by
  rw [pFreeFactorial_succ, ite_eq_left h, mul_one]

/-- If `p` does not divide `N + 1`, then `f_p(N + 1) = f_p(N) * (N + 1)`. -/
theorem pFreeFactorial_succ_of_not_dvd (h : ¬p ∣ N + 1) :
    pFreeFactorial p (N + 1) = pFreeFactorial p N * (N + 1) := by
  rw [pFreeFactorial_succ, ite_eq_right h]

/-- **The block product of the `p`-free factorial.** The factors of `f_p(M + K)` above `M` are the
`M + j` with `1 ≤ j ≤ K` and `¬p ∣ M + j`. -/
theorem pFreeFactorial_add (p M K : ℕ) :
    pFreeFactorial p (M + K) =
      pFreeFactorial p M * ∏ j ∈ (Icc 1 K).filter (fun j ↦ ¬p ∣ M + j), (M + j) := by
  simp only [pFreeFactorial_def, prod_filter, ← Finset.Ico_add_one_right_eq_Icc]
  rw [← prod_Ico_consecutive _ (Nat.le_add_left 1 M)
      (Nat.add_le_add_right (Nat.le_add_right M K) 1),
    prod_Ico_add (fun i ↦ if ¬p ∣ i then i else 1) 1 (K + 1) M, add_comm 1 M,
    add_comm (K + 1) M, ← add_assoc]

/-- If `p ∣ M`, the factors of `f_p(M + K)` above `M` are the `M + j` with `1 ≤ j ≤ K` and
`¬p ∣ j`. -/
theorem pFreeFactorial_add_of_dvd {M : ℕ} (hM : p ∣ M) (K : ℕ) :
    pFreeFactorial p (M + K) =
      pFreeFactorial p M * ∏ j ∈ (Icc 1 K).filter (fun j ↦ ¬p ∣ j), (M + j) := by
  rw [pFreeFactorial_add]
  simp only [Nat.dvd_add_right hM]

/-- The `2`-free factorial of `2 * M` is the product of the first `M` odd numbers. -/
theorem pFreeFactorial_two_two_mul (M : ℕ) :
    pFreeFactorial 2 (2 * M) = ∏ k ∈ range M, (2 * k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add_one, pFreeFactorial_succ_of_dvd (by omega),
      pFreeFactorial_succ_of_not_dvd (by omega), ih, prod_range_succ]

/-- The `p`-free factorial is positive. -/
theorem pFreeFactorial_pos (p N : ℕ) : 0 < pFreeFactorial p N :=
  prod_pos fun _ hi ↦ (mem_Icc.1 (mem_filter.1 hi).1).1

/-- The `p`-free factorial is nonzero. -/
theorem pFreeFactorial_ne_zero (p N : ℕ) : pFreeFactorial p N ≠ 0 :=
  (pFreeFactorial_pos p N).ne'

/-- **The factorial through the `p`-free factorial**: `N! = p ^ ⌊N / p⌋ * ⌊N / p⌋! * f_p(N)`, for
every `p`. For `p = 0` and `p = 1` it reads `N! = N!` and `N! = N! * 1`. -/
theorem factorial_eq_pow_mul_factorial_mul_pFreeFactorial (p N : ℕ) :
    N ! = p ^ (N / p) * (N / p)! * pFreeFactorial p N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [factorial_succ, pFreeFactorial_succ, ih]
    split_ifs with h
    · rw [Nat.succ_div_of_dvd h, pow_succ, factorial_succ, mul_one]
      have hmul : p * (N / p + 1) = N + 1 := by
        rw [← Nat.succ_div_of_dvd h]
        exact Nat.mul_div_cancel' h
      rw [← hmul]
      ring
    · rw [Nat.succ_div_of_not_dvd h]
      ring

/-- For `p ≠ 0`, `(k p)! = p ^ k * k! * f_p(k p)`. -/
theorem factorial_mul_eq_pow_mul_factorial_mul_pFreeFactorial (hp : p ≠ 0) (k : ℕ) :
    (k * p)! = p ^ k * k ! * pFreeFactorial p (k * p) := by
  have h := factorial_eq_pow_mul_factorial_mul_pFreeFactorial p (k * p)
  rwa [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp)] at h

/-- The `p`-free factorial of `N` divides `N!`. -/
theorem pFreeFactorial_dvd_factorial (p N : ℕ) : pFreeFactorial p N ∣ N ! :=
  Dvd.intro_left _ (factorial_eq_pow_mul_factorial_mul_pFreeFactorial p N).symm

/-- For a prime `p`, `p` does not divide the `p`-free factorial. -/
theorem Prime.not_dvd_pFreeFactorial (hp : p.Prime) (N : ℕ) : ¬p ∣ pFreeFactorial p N := by
  rw [pFreeFactorial_def, Prime.dvd_finsetProd_iff hp.prime]
  rintro ⟨i, hi, hdvd⟩
  exact (mem_filter.1 hi).2 hdvd

/-- For a prime `p`, the `p`-free factorial is prime to `p`. -/
theorem Prime.coprime_pFreeFactorial (hp : p.Prime) (N : ℕ) : p.Coprime (pFreeFactorial p N) :=
  (hp.coprime_iff_not_dvd).2 (hp.not_dvd_pFreeFactorial N)

/-- `f_p(p) = (p - 1)!`: the integers `1 ≤ i ≤ p` not divisible by `p` are `1, …, p - 1`. -/
@[simp]
theorem pFreeFactorial_self (p : ℕ) : pFreeFactorial p p = (p - 1)! := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have h := factorial_eq_pow_mul_factorial_mul_pFreeFactorial p p
  rw [Nat.div_self hp, pow_one, factorial_one, mul_one] at h
  exact (Nat.eq_of_mul_eq_mul_left hp ((Nat.mul_factorial_pred hp.ne').trans h)).symm

/-- `f_0(N) = N!`: no positive integer is divisible by `0`. -/
@[simp]
theorem pFreeFactorial_zero_left (N : ℕ) : pFreeFactorial 0 N = N ! := by
  simpa using (factorial_eq_pow_mul_factorial_mul_pFreeFactorial 0 N).symm

/-- `f_1(N) = 1`: every integer is divisible by `1`. -/
@[simp]
theorem pFreeFactorial_one_left (N : ℕ) : pFreeFactorial 1 N = 1 := by
  simp [pFreeFactorial_def]

end Nat

/-- **Wilson's theorem for the `p`-free factorial**: for a prime `p`, `f_p(p) = -1` in
`ZMod p`. -/
theorem ZMod.natCast_pFreeFactorial_self (p : ℕ) [Fact p.Prime] :
    (Nat.pFreeFactorial p p : ZMod p) = -1 := by
  rw [Nat.pFreeFactorial_self, ZMod.wilsons_lemma]

namespace Nat

/-! ### Examples -/

/-- `f_3(6) = 1 * 2 * 4 * 5 = 40`, `f_2(4) = 1 * 3 = 3` and `f_5(5) = 4! = 24`. -/
example : pFreeFactorial 3 6 = 40 ∧ pFreeFactorial 2 4 = 3 ∧ pFreeFactorial 5 5 = 24 := by
  decide

/-- `6! = 3 ^ 2 * 2! * f_3(6) = 9 * 2 * 40`. -/
example : 6 ! = 3 ^ 2 * 2 ! * pFreeFactorial 3 6 := by
  decide

/-- The `2`-free factorial of `6` is `15`, not the odd part `45` of `6! = 2 ^ 4 * 45`. -/
example : pFreeFactorial 2 6 = 15 ∧ 6 ! = 2 ^ 4 * 45 := by
  decide

end Nat
