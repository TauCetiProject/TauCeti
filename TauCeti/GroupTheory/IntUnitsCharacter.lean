/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Data.Int.Order.Units
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Characters of the group of signs

The group of integer units `ℤˣ = {±1}` has exponent two, so every character `χ : ℤˣ →* Mˣ` of it
is its own inverse: `χ * χ = 1` as a homomorphism (`MonoidHom.signCharacter_mul_self`) and
`χ g * χ g = 1` on values (`MonoidHom.signCharacter_val_mul_self`). A character that is not the
trivial one therefore has order exactly two (`MonoidHom.orderOf_signCharacter`).

These are the arithmetic facts behind the sign line of a marked double cover: the character
line bundle of `χ` is its own tensor inverse, and its class in a Picard group has order two.
-/

public section

namespace MonoidHom

variable {M : Type*}

section Monoid

variable [Monoid M]

/-- Every value of a character of the group of signs squares to one. -/
theorem signCharacter_val_mul_self (χ : ℤˣ →* Mˣ) (g : ℤˣ) : (χ g : M) * (χ g : M) = 1 := by
  rw [← Units.val_mul, ← map_mul, Int.units_mul_self, map_one, Units.val_one]

end Monoid

section CommMonoid

variable [CommMonoid M]

/-- A character of the group of signs is its own inverse. -/
theorem signCharacter_mul_self (χ : ℤˣ →* Mˣ) : χ * χ = 1 := by
  ext g
  rw [mul_apply, ← map_mul, Int.units_mul_self, map_one, one_apply]

/-- A nontrivial character of the group of signs has order exactly two. -/
theorem orderOf_signCharacter {χ : ℤˣ →* Mˣ} (hχ : χ ≠ 1) : orderOf χ = 2 :=
  orderOf_eq_prime (by rw [pow_two]; exact signCharacter_mul_self χ) hχ

end CommMonoid

end MonoidHom
