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
import TauCeti.Algebra.CharP.ZModCast
import TauCeti.LinearAlgebra.Matrix.Hankel

/-!
# Touchard's congruence for the Bell numbers

Let `L : R[X] →ₗ[R] R` be a linear functional with `L (X ^ n) = ϖ n` for every `n`, where `ϖ n`
is the Bell number `Nat.bell n` (for example the Riesz functional `TauCeti.rieszFunctional` of
the Bell numbers). The recurrence `ϖ (n + 1) = ∑ C(n, i) ϖ (n - i)` says that
`L (X q) = L (q.comp (X + 1))`. With the falling factorial polynomials this gives
`L (X^(k↓) q) = L (q.comp (X + k))`, and in prime characteristic `p`, where
`X^(p↓) = X ^ p - X`, it gives Touchard's congruence `ϖ (n + p ^ m) ≡ m ϖ n + ϖ (n + 1) (mod p)`.

## Main statements

* `TauCeti.map_X_mul_of_bell`: `L (X q) = L (q.comp (X + 1))` over a semiring.
* `TauCeti.map_descPochhammer_mul_of_bell`: `L (X^(k↓) q) = L (q.comp (X + k))` over a
  commutative ring.
* `TauCeti.map_X_pow_prime_pow_mul_of_bell`: in prime characteristic `p`,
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

section Semiring

variable {R : Type*} [Semiring R] {L : R[X] →ₗ[R] R}

/-- If `L (X ^ n) = ϖ n` for every `n`, then `L ((X + 1) ^ n) = ϖ (n + 1)`: this is the
recurrence `Nat.bell_succ'`. -/
theorem map_X_add_one_pow_of_bell (hL : ∀ n, L (X ^ n) = Nat.bell n) (n : ℕ) :
    L ((X + 1) ^ n) = Nat.bell (n + 1) := by
  rw [add_comm, (Commute.one_left X).add_pow', Nat.bell_succ', map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [one_pow, one_mul, map_nsmul, hL, nsmul_eq_mul, Nat.cast_mul]

/-- If `L (X ^ n) = ϖ n` for every `n`, then multiplication by `X` and the shift
`q ↦ q.comp (X + 1)` have the same image under `L`. -/
theorem map_X_mul_of_bell (hL : ∀ n, L (X ^ n) = Nat.bell n) (q : R[X]) :
    L (X * q) = L (q.comp (X + 1)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, add_comp, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [X_mul_monomial, monomial_comp, ← C_mul_X_pow_eq_monomial]
    simp [← smul_eq_C_mul, hL, map_X_add_one_pow_of_bell hL]

end Semiring

section CommRing

variable {R : Type*} [CommRing R] {L : R[X] →ₗ[R] R}

/-- If `L (X ^ n) = ϖ n` for every `n`, then multiplication by the falling factorial `X^(k↓)`
and the shift `q ↦ q.comp (X + k)` have the same image under `L`. -/
theorem map_descPochhammer_mul_of_bell (hL : ∀ n, L (X ^ n) = Nat.bell n) (k : ℕ) (q : R[X]) :
    L (descPochhammer R k * q) = L (q.comp (X + (k : R[X]))) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_left, mul_assoc, map_X_mul_of_bell hL, mul_comp, comp_assoc]
    simp [ih, comp_assoc, add_assoc]

variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- If `L (X ^ n) = ϖ n` for every `n`, then in prime characteristic `p` multiplication by
`X ^ p` and by `X + 1` have the same image under `L`. -/
theorem map_X_pow_char_mul_of_bell (hL : ∀ n, L (X ^ n) = Nat.bell n) (q : R[X]) :
    L (X ^ p * q) = L ((X + 1) * q) := by
  have h := map_descPochhammer_mul_of_bell hL p q
  rw [descPochhammer_eq_X_pow_sub_X, CharP.cast_eq_zero, add_zero, comp_X, sub_mul, map_sub,
    sub_eq_iff_eq_add] at h
  rw [h, add_mul, one_mul, map_add, add_comm]

/-- If `L (X ^ n) = ϖ n` for every `n`, then in prime characteristic `p` multiplication by
`(X ^ p) ^ n` and by `(X + 1) ^ n` have the same image under `L`. -/
theorem map_X_pow_char_pow_mul_of_bell (hL : ∀ n, L (X ^ n) = Nat.bell n) (n : ℕ) (q : R[X]) :
    L ((X ^ p) ^ n * q) = L ((X + 1) ^ n * q) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (X ^ p), mul_assoc, ih, mul_left_comm, map_X_pow_char_mul_of_bell p hL,
      mul_left_comm, ← mul_assoc, ← pow_succ]

/-- If `L (X ^ n) = ϖ n` for every `n`, then in prime characteristic `p`,
`L (X ^ p ^ m q) = L (X q) + m L q`. -/
theorem map_X_pow_prime_pow_mul_of_bell (hL : ∀ n, L (X ^ n) = Nat.bell n) (m : ℕ)
    (q : R[X]) : L (X ^ p ^ m * q) = L (X * q) + m * L q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' p m, pow_mul, map_X_pow_char_pow_mul_of_bell p hL, add_pow_char_pow, one_pow,
      add_one_mul, map_add, ih]
    push_cast
    ring

end CommRing

/-- **Touchard's congruence** for prime powers: `ϖ (n + p ^ m) ≡ m ϖ n + ϖ (n + 1) (mod p)` for
every prime `p` and all `m, n`. The case `m = 1` is Touchard's congruence
`ϖ (n + p) ≡ ϖ n + ϖ (n + 1) (mod p)`. -/
theorem bell_add_prime_pow_modEq {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    Nat.bell (n + p ^ m) ≡ m * Nat.bell n + Nat.bell (n + 1) [MOD p] := by
  have := Fact.mk hp
  have hL := rieszFunctional_X_pow fun k ↦ (Nat.bell k : ZMod p)
  have h := map_X_pow_prime_pow_mul_of_bell p hL m (X ^ n)
  rw [← pow_add, ← pow_succ', hL, hL, hL, add_comm (p ^ m)] at h
  rw [← ZMod.natCast_eq_natCast_iff, h, Nat.cast_add, Nat.cast_mul, add_comm]

end TauCeti
