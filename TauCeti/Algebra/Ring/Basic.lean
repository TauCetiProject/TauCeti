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
# Elementary semiring identities and products up to sign

In a semiring, `4 ^ n = 2 ^ (2 * n)`.

In a semiring without zero divisors, if `p₀ p₁ = 0`, `q₀ q₁ = 0`, `p₀ + q₀ = 1` and
`p₁ + q₁ = 1`, then `(p₀, p₁, q₀, q₁)` is `(1, 0, 0, 1)` or `(0, 1, 1, 0)`: one factor of each
product vanishes, and the sums force the other entries.

## Main results

* `TauCeti.four_pow_eq_two_pow_two_mul`: `4 ^ n = 2 ^ (2 * n)`.
* `TauCeti.eq_one_and_eq_zero_or_eq_zero_and_eq_one_of_mul_eq_zero`: the two solutions above.
* `TauCeti.mul_eq_mul_or_eq_neg_mul`: products of elements that agree up to sign agree up to sign.
* `TauCeti.mul_inv_eq_or_eq_neg`: cancelling a factor in an equality up to sign.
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

/-- With distributive negation, the product of two terms that agree with their respective
reference terms up to sign agrees with the product of the reference terms up to sign. -/
theorem mul_eq_mul_or_eq_neg_mul {M : Type*} [Mul M] [HasDistribNeg M]
    {a b x y : M} (ha : a = x ∨ a = -x) (hb : b = y ∨ b = -y) :
    a * b = x * y ∨ a * b = -(x * y) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (mul_neg _ _)
  · exact Or.inr (neg_mul _ _)
  · exact Or.inl (neg_mul_neg _ _)

/-- In a group with distributive negation, if `a` agrees with `y * p` up to sign, then
`a * p⁻¹` agrees with `y` up to sign. -/
theorem mul_inv_eq_or_eq_neg {G : Type*} [Group G] [HasDistribNeg G] {a p y : G}
    (h : a = y * p ∨ a = -(y * p)) : a * p⁻¹ = y ∨ a * p⁻¹ = -y := by
  rcases h with h | h
  · exact Or.inl (mul_inv_eq_iff_eq_mul.mpr h)
  · exact Or.inr (mul_inv_eq_iff_eq_mul.mpr (by simpa only [neg_mul] using h))

end TauCeti
