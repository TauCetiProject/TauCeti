/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

import TauCeti.AlgebraicTopology.Spectra.HighPowered

/-!
# Examples of high-powered integers

These examples check, from a downstream module and through the public API only, the boundary
cases that distinguish `Nat.HighPowered` from nearby conditions:

* `1`, `9 = 3²`, `16 = 2⁴` and `64 = 2⁶` are high-powered;
* `0` is not, although every prime exponent of `0` is zero, so positivity is a separate condition;
* `3` and `12 = 2² · 3` are not: their exponent at `3` is one;
* `8 = 2³` and `32 = 2⁵` are not: their `2`-adic exponents are odd, although that of `32` is at
  least four;
* `4 = 2²` is not, although `2` is at least the odd-prime bound, so the bound at `2` differs;
* `6 ⁴ = 1296` is high-powered and divisible by `6`, while `6 ²` is not.
-/

open Nat TauCeti

example : (1 : ℕ).HighPowered := highPowered_one

example : (9 : ℕ).HighPowered :=
  (prime_three.highPowered_pow_iff (k := 2) two_ne_zero).mpr (by simp)

example : (16 : ℕ).HighPowered :=
  (prime_two.highPowered_pow_iff (k := 4) four_ne_zero).mpr (by simp [Nat.even_iff])

example : (64 : ℕ).HighPowered :=
  (prime_two.highPowered_pow_iff (k := 6) (by decide)).mpr (by simp [Nat.even_iff])

-- Every prime exponent of `0` is zero, but `0` is not positive.
example : (∀ p, (0 : ℕ).factorization p = 0) ∧ ¬ (0 : ℕ).HighPowered :=
  ⟨by simp, not_highPowered_zero⟩

example : ¬ (3 : ℕ).HighPowered := prime_three.not_highPowered

-- `12 = 4 · 3` with `4` and `3` coprime, and the factor `3` is not high-powered.
example : ¬ (12 : ℕ).HighPowered := by
  rw [show (12 : ℕ) = 4 * 3 by rfl, (by decide : Nat.Coprime 4 3).highPowered_mul_iff]
  exact fun h ↦ prime_three.not_highPowered h.2

-- The `2`-adic exponent `3` of `8` is odd.
example : ¬ (8 : ℕ).HighPowered := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl, prime_two.highPowered_pow_iff three_ne_zero]
  simp [Nat.even_iff]

-- The `2`-adic exponent `5` of `32` is at least four but odd.
example : ¬ (32 : ℕ).HighPowered := by
  rw [show (32 : ℕ) = 2 ^ 5 by rfl, prime_two.highPowered_pow_iff (by decide)]
  simp [Nat.even_iff]

-- The `2`-adic exponent `2` of `4` meets the odd-prime bound but not the bound at `2`.
example : E1QuotientExponent 3 2 ∧ ¬ (4 : ℕ).HighPowered := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, prime_two.highPowered_pow_iff two_ne_zero]
  simp

-- `6` divides the high-powered integer `6 ^ 4`, but `6 ^ 2` is not high-powered.
example : 6 ∣ 6 ^ 4 ∧ (6 ^ 4 : ℕ).HighPowered ∧ ¬ (6 ^ 2 : ℕ).HighPowered := by
  refine ⟨dvd_pow_self 6 four_ne_zero, Even.highPowered_pow (by decide) le_rfl (by decide), ?_⟩
  rw [show (6 ^ 2 : ℕ) = 4 * 9 by rfl, (by decide : Nat.Coprime 4 9).highPowered_mul_iff,
    show (4 : ℕ) = 2 ^ 2 by rfl, prime_two.highPowered_pow_iff two_ne_zero]
  simp
