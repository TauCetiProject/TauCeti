/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.LinearAlgebra.Matrix.Hankel
import TauCeti.Algebra.CharP.ZModCast

/-!
# Touchard's congruence for the Bell numbers

Let `L : R[X] →ₗ[R] R` be the Riesz functional `TauCeti.rieszFunctional` of the Bell numbers,
the linear functional with `L (X ^ n) = ϖ n` for every `n`, where `ϖ n` is the Bell number
`Nat.bell n`. The recurrence `ϖ (n + 1) = ∑ C(n, i) ϖ (n - i)` says that
`L (X q) = L (q.comp (X + 1))`. With the falling factorial polynomials this gives
`L (X^(k↓) q) = L (q.comp (X + k))`, and in prime characteristic `p`, where
`X^(p↓) = X ^ p - X`, it gives Touchard's congruence `ϖ (n + p ^ m) ≡ m ϖ n + ϖ (n + 1) (mod p)`.

## Main statements

* `TauCeti.rieszFunctional_bell_X_mul`: `L (X q) = L (q.comp (X + 1))`.
* `TauCeti.rieszFunctional_bell_descPochhammer_mul`: `L (X^(k↓) q) = L (q.comp (X + k))`.
* `TauCeti.rieszFunctional_bell_X_pow_char_pow_mul`: in prime characteristic `p`,
  `L (X ^ p ^ m q) = L (X q) + m L q`.
* `TauCeti.bell_add_prime_pow_modEq`: `ϖ (n + p ^ m) ≡ m ϖ n + ϖ (n + 1) (mod p)` for every
  prime `p` and all `m, n`.

## References

* L. Comtet, *Advanced Combinatorics*, revised and enlarged ed., Reidel, 1974, Chapter V,
  Exercise 11, p. 225.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The Riesz functional of the Bell numbers sends `(X + 1) ^ n` to `ϖ (n + 1)`: this is the
recurrence `Nat.bell_succ'`. -/
theorem rieszFunctional_bell_X_add_one_pow (n : ℕ) :
    rieszFunctional (fun k ↦ (Nat.bell k : R)) ((X + 1) ^ n) = Nat.bell (n + 1) := by
  rw [add_comm, (Commute.one_left X).add_pow', Nat.bell_succ', map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [one_pow, one_mul, map_nsmul, rieszFunctional_X_pow, nsmul_eq_mul, Nat.cast_mul]

/-- Under the Riesz functional of the Bell numbers, multiplication by `X` and the shift
`q ↦ q.comp (X + 1)` have the same image. -/
theorem rieszFunctional_bell_X_mul (q : R[X]) :
    rieszFunctional (fun k ↦ (Nat.bell k : R)) (X * q) =
      rieszFunctional (fun k ↦ (Nat.bell k : R)) (q.comp (X + 1)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, add_comp, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [X_mul_monomial, monomial_comp, ← C_mul_X_pow_eq_monomial]
    simp [← smul_eq_C_mul, rieszFunctional_bell_X_add_one_pow]

end CommSemiring

section CommRing

variable [CommRing R]

/-- Under the Riesz functional of the Bell numbers, multiplication by the falling factorial
`X^(k↓)` and the shift `q ↦ q.comp (X + k)` have the same image. -/
theorem rieszFunctional_bell_descPochhammer_mul (k : ℕ) (q : R[X]) :
    rieszFunctional (fun k ↦ (Nat.bell k : R)) (descPochhammer R k * q) =
      rieszFunctional (fun k ↦ (Nat.bell k : R)) (q.comp (X + (k : R[X]))) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_left, mul_assoc, rieszFunctional_bell_X_mul, mul_comp, comp_assoc]
    simp [ih, comp_assoc, add_assoc]

variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- In prime characteristic `p`, multiplication by `X ^ p` and by `X + 1` have the same image
under the Riesz functional of the Bell numbers. -/
theorem rieszFunctional_bell_X_pow_char_mul (q : R[X]) :
    rieszFunctional (fun k ↦ (Nat.bell k : R)) (X ^ p * q) =
      rieszFunctional (fun k ↦ (Nat.bell k : R)) ((X + 1) * q) := by
  have h := rieszFunctional_bell_descPochhammer_mul p q
  rw [descPochhammer_eq_X_pow_sub_X, CharP.cast_eq_zero, add_zero, comp_X, sub_mul, map_sub,
    sub_eq_iff_eq_add] at h
  rw [h, add_mul, one_mul, map_add, add_comm]

/-- In prime characteristic `p`, multiplication by `X ^ (p * n)` and by `(X + 1) ^ n` have the
same image under the Riesz functional of the Bell numbers. -/
theorem rieszFunctional_bell_X_pow_char_mul_mul (n : ℕ) (q : R[X]) :
    rieszFunctional (fun k ↦ (Nat.bell k : R)) (X ^ (p * n) * q) =
      rieszFunctional (fun k ↦ (Nat.bell k : R)) ((X + 1) ^ n * q) := by
  rw [pow_mul]
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (X ^ p), mul_assoc, ih, mul_left_comm, rieszFunctional_bell_X_pow_char_mul p,
      mul_left_comm, ← mul_assoc, ← pow_succ]

/-- In prime characteristic `p`, the Riesz functional `L` of the Bell numbers satisfies
`L (X ^ p ^ m q) = L (X q) + m L q`. -/
theorem rieszFunctional_bell_X_pow_char_pow_mul (m : ℕ) (q : R[X]) :
    rieszFunctional (fun k ↦ (Nat.bell k : R)) (X ^ p ^ m * q) =
      rieszFunctional (fun k ↦ (Nat.bell k : R)) (X * q) +
        m * rieszFunctional (fun k ↦ (Nat.bell k : R)) q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' p m, rieszFunctional_bell_X_pow_char_mul_mul p, add_pow_char_pow,
      one_pow, add_one_mul, map_add, ih]
    push_cast
    ring

end CommRing

/-- **Touchard's congruence** for prime powers: `ϖ (n + p ^ m) ≡ m ϖ n + ϖ (n + 1) (mod p)` for
every prime `p` and all `m, n`. The case `m = 1` is Touchard's congruence
`ϖ (n + p) ≡ ϖ n + ϖ (n + 1) (mod p)`. -/
theorem bell_add_prime_pow_modEq {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    Nat.bell (n + p ^ m) ≡ m * Nat.bell n + Nat.bell (n + 1) [MOD p] := by
  have := Fact.mk hp
  have h := rieszFunctional_bell_X_pow_char_pow_mul (R := ZMod p) p m (X ^ n)
  rw [← pow_add, ← pow_succ', rieszFunctional_X_pow, rieszFunctional_X_pow, rieszFunctional_X_pow,
    add_comm (p ^ m)] at h
  rw [← ZMod.natCast_eq_natCast_iff, h, Nat.cast_add, Nat.cast_mul, add_comm]

end TauCeti
