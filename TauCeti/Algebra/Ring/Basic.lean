/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Basic

/-!
# Elementary identities in semirings and rings

In a semiring, `4 ^ n = 2 ^ (2 * n)`.

In a semiring without zero divisors, if `p₀ p₁ = 0`, `q₀ q₁ = 0`, `p₀ + q₀ = 1` and
`p₁ + q₁ = 1`, then `(p₀, p₁, q₀, q₁)` is `(1, 0, 0, 1)` or `(0, 1, 1, 0)`: one factor of each
product vanishes, and the sums force the other entries.

## Main results

* `TauCeti.pow_succ_sub_pow_succ` expands a difference of powers in any ring.
* `TauCeti.four_pow_eq_two_pow_two_mul`: `4 ^ n = 2 ^ (2 * n)`.
* `TauCeti.eq_one_and_eq_zero_or_eq_zero_and_eq_one_of_mul_eq_zero`: the two solutions above.
-/

public section

namespace TauCeti

/-- Expand a difference of powers recursively without assuming commutativity. -/
theorem pow_succ_sub_pow_succ {R : Type*} [Ring R] (p q : R) (s : ℕ) :
    p ^ (s + 1) - q ^ (s + 1) = p ^ s * (p - q) + (p ^ s - q ^ s) * q := by
  rw [mul_sub, sub_mul, pow_succ, pow_succ q, sub_add_sub_cancel]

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

end TauCeti
