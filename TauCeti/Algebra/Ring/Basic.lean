/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Defs

/-!
# Basic lemmas on semirings

Two products with an `if _ then _ else 0` factor agree when the conditions are equivalent and the
products of the branches agree under the condition.

In a semiring without zero divisors, if `p₀ p₁ = 0`, `q₀ q₁ = 0`, `p₀ + q₀ = 1` and
`p₁ + q₁ = 1`, then `(p₀, p₁, q₀, q₁)` is `(1, 0, 0, 1)` or `(0, 1, 1, 0)`: one factor of each
product vanishes, and the sums force the other entries.

## Main results

* `TauCeti.mul_ite_zero_eq_mul_ite_zero`: `a * (if p then b else 0) = c * (if p' then d else 0)`
  when `p ↔ p'` and `p → a * b = c * d`.
* `TauCeti.eq_one_and_eq_zero_or_eq_zero_and_eq_one_of_mul_eq_zero`: the two solutions above.
-/

public section

namespace TauCeti

/-- Two products `a * (if p then b else 0)` and `c * (if p' then d else 0)` agree when `p ↔ p'`
and `a * b = c * d` under `p`. -/
theorem mul_ite_zero_eq_mul_ite_zero {R : Type*} [MulZeroClass R] {p p' : Prop} [Decidable p]
    [Decidable p'] {a b c d : R} (h : p ↔ p') (habcd : p → a * b = c * d) :
    a * (if p then b else 0) = c * (if p' then d else 0) := by
  by_cases hp : p
  · simpa [hp, h.1 hp] using habcd hp
  · simp [hp, mt h.2 hp]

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
