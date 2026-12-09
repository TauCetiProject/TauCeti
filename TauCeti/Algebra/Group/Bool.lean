/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Ring.Int.Units

/-!
# Signs as Booleans

A Boolean `s` acts as a sign on a type with an involutive inversion, sending `g` to
`cond s g g⁻¹`: `true` keeps `g` and `false` inverts it. This is how the letters `x ^ ±1` of
signed words are evaluated. As a unit of `ℤ`, the sign of `s` is `1` for `true` and `-1` for
`false` (`Bool.toUnitsInt`).

## Main definitions

* `Bool.toUnitsInt`: the sign `±1 : ℤˣ` of a Boolean.

## Main results

* `Bool.cond_cond_inv`: applying the same sign twice, the second time to the result of the first,
  returns the element.
* `Bool.inv_cond_inv`: inverting a signed element flips the sign.
* `Bool.cond_inv_eq_of_mul_ne_one`: two signed copies of an element whose product is not the
  identity have the same sign value.
* `Bool.toUnitsInt_mul_toUnitsInt`, `Bool.val_toUnitsInt_mul_toUnitsInt`: the product of two
  signs is `1` exactly when the Booleans agree.
* `Bool.toUnitsInt_injective`: distinct Booleans have distinct signs.
-/

public section

/-- Raising an element to a sign twice returns the element. -/
theorem Bool.cond_cond_inv {G : Type*} [InvolutiveInv G] (s : Bool) (g : G) :
    cond s (cond s g g⁻¹) (cond s g g⁻¹)⁻¹ = g := by
  cases s <;> simp

/-- Inverting a signed element flips the sign. -/
theorem Bool.inv_cond_inv {G : Type*} [InvolutiveInv G] (s : Bool) (g : G) :
    (cond s g g⁻¹)⁻¹ = cond (!s) g g⁻¹ := by
  cases s <;> simp

/-- Two signed copies of an element whose product is not the identity are equal: opposite signs
would multiply to the identity. -/
theorem Bool.cond_inv_eq_of_mul_ne_one {G : Type*} [Group G] {g : G} {s t : Bool}
    (h : cond s g g⁻¹ * cond t g g⁻¹ ≠ 1) : cond t g g⁻¹ = cond s g g⁻¹ := by
  cases s <;> cases t <;> simp_all

/-- The sign of a Boolean as a unit of `ℤ`: `1` for `true` and `-1` for `false`. -/
def Bool.toUnitsInt (e : Bool) : ℤˣ :=
  if e then 1 else -1

/-- The sign of `true` is `1`. -/
@[simp]
theorem Bool.toUnitsInt_true : true.toUnitsInt = 1 := by
  simp [Bool.toUnitsInt]

/-- The sign of `false` is `-1`. -/
@[simp]
theorem Bool.toUnitsInt_false : false.toUnitsInt = -1 := by
  simp [Bool.toUnitsInt]

/-- The product of the signs of two Booleans is `1` when they agree and `-1` otherwise. -/
theorem Bool.toUnitsInt_mul_toUnitsInt (e e' : Bool) :
    e.toUnitsInt * e'.toUnitsInt = if e = e' then 1 else -1 := by
  cases e <;> cases e' <;> simp

/-- The product of the signs of two Booleans, as an integer. -/
theorem Bool.val_toUnitsInt_mul_toUnitsInt (e e' : Bool) :
    ((e.toUnitsInt * e'.toUnitsInt : ℤˣ) : ℤ) = if e = e' then 1 else -1 := by
  cases e <;> cases e' <;> simp

/-- Two Booleans have the same sign exactly when they are equal. -/
theorem Bool.toUnitsInt_injective : Function.Injective Bool.toUnitsInt := by
  intro e e'
  cases e <;> cases e' <;> simp [Units.ext_iff]
