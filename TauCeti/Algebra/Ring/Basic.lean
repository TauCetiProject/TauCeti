/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Cast.Basic

/-!
# Elementary identities in semirings

In a semiring, `4 ^ n = 2 ^ (2 * n)`.

In a semiring without zero divisors, if `p₀ p₁ = 0`, `q₀ q₁ = 0`, `p₀ + q₀ = 1` and
`p₁ + q₁ = 1`, then `(p₀, p₁, q₀, q₁)` is `(1, 0, 0, 1)` or `(0, 1, 1, 0)`: one factor of each
product vanishes, and the sums force the other entries.

## Main results

* `TauCeti.four_pow_eq_two_pow_two_mul`: `4 ^ n = 2 ^ (2 * n)`.
* `TauCeti.eq_one_and_eq_zero_or_eq_zero_and_eq_one_of_mul_eq_zero`: the two solutions above.
* `TauCeti.ite_mul_ite_eq_natCast_mul`: the product of the casts of `m` and `n`, each replaced by
  zero unless a condition holds, is the cast of `m * n` if both conditions hold whenever `m` and `n`
  are nonzero.
-/

public section

namespace TauCeti

/-- A power of `4` is the power of `2` with twice the exponent. -/
theorem four_pow_eq_two_pow_two_mul {R : Type*} [Semiring R] (n : ℕ) :
    (4 : R) ^ n = 2 ^ (2 * n) := by
  rw [pow_mul, sq, two_mul, two_add_two_eq_four]

/-- If `p₀ p₁ = 0`, `q₀ q₁ = 0`, `p₀ + q₀ = 1` and `p₁ + q₁ = 1` in a semiring without zero
divisors, then `(p₀, p₁, q₀, q₁)` is `(1, 0, 0, 1)` or `(0, 1, 1, 0)`. -/
theorem eq_one_and_eq_zero_or_eq_zero_and_eq_one_of_mul_eq_zero {R : Type*} [NonAssocSemiring R]
    [NoZeroDivisors R] {p₀ p₁ q₀ q₁ : R} (hp : p₀ * p₁ = 0) (hq : q₀ * q₁ = 0)
    (h₀ : p₀ + q₀ = 1) (h₁ : p₁ + q₁ = 1) :
    (p₀ = 1 ∧ p₁ = 0 ∧ q₀ = 0 ∧ q₁ = 1) ∨ (p₀ = 0 ∧ p₁ = 1 ∧ q₀ = 1 ∧ q₁ = 0) := by
  rcases mul_eq_zero.1 hp with rfl | rfl
  · obtain rfl : q₀ = 1 := by simpa using h₀
    obtain rfl : q₁ = 0 := by simpa using hq
    exact Or.inr ⟨rfl, by simpa using h₁, rfl, rfl⟩
  · obtain rfl : q₁ = 1 := by simpa using h₁
    obtain rfl : q₀ = 0 := by simpa using hq
    exact Or.inl ⟨by simpa using h₀, rfl, rfl, rfl⟩

/-- The product of the casts of two natural numbers `m` and `n`, which are replaced by zero unless
the conditions `p` and `q` hold, is the cast of `m * n`, if `p` and `q` hold whenever neither number
is zero. -/
theorem ite_mul_ite_eq_natCast_mul {R : Type*} [NonAssocSemiring R] {p q : Prop} [Decidable p]
    [Decidable q] {m n : ℕ} (h : m ≠ 0 → n ≠ 0 → p ∧ q) :
    (if p then (m : R) else 0) * (if q then (n : R) else 0) = (m * n : ℕ) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_left (h hm hn).1, ite_eq_left (h hm hn).2, Nat.cast_mul]

end TauCeti
