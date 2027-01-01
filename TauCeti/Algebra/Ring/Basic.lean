/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Basic

/-!
# Elementary identities in semirings and rings

In a semiring, `4 ^ n = 2 ^ (2 * n)`.

In a semiring without zero divisors, if `p₀ p₁ = 0`, `q₀ q₁ = 0`, `p₀ + q₀ = 1` and
`p₁ + q₁ = 1`, then `(p₀, p₁, q₀, q₁)` is `(1, 0, 0, 1)` or `(0, 1, 1, 0)`: one factor of each
product vanishes, and the sums force the other entries.

In a ring, a left inverse `a` of `b` differs from an approximate right inverse `c` by `-a` times the
error `b c - 1`.

## Main results

* `TauCeti.four_pow_eq_two_pow_two_mul`: `4 ^ n = 2 ^ (2 * n)`.
* `TauCeti.eq_one_and_eq_zero_or_eq_zero_and_eq_one_of_mul_eq_zero`: the two solutions above.
* `TauCeti.sub_eq_neg_mul_mul_sub_one_of_mul_eq_one`: if `a b = 1`, then `a - c = -a (b c - 1)`.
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

/-- If `a` is a left inverse of `b`, then `a - c = -a (b c - 1)` for every `c`: the difference of
`a` and an approximate right inverse `c` of `b` is controlled by the error `b c - 1`. -/
theorem sub_eq_neg_mul_mul_sub_one_of_mul_eq_one {R : Type*} [Ring R] {a b : R} (h : a * b = 1)
    (c : R) : a - c = -(a * (b * c - 1)) := by
  rw [mul_sub, ← mul_assoc, h, one_mul, mul_one, neg_sub]

end TauCeti
