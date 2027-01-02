/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.ZMod.IntUnitsPower

/-!
# The Koszul bicharacter

For a commutative semiring `ι` with `Module ι (Additive ℤˣ)`, `TauCeti.koszulBichar` gives the
sign for interchanging two homogeneous factors as a multiplicative character in each degree, with
values in a commutative ring `R`. `TauCeti.koszulBicharUnits` is the same character with values in
the units of `R`.
-/

public section

variable (R : Type*) [CommRing R] {ι : Type*} [CommSemiring ι] [Module ι (Additive ℤˣ)]

/-- The Koszul bicharacter with values in the units of the ground ring. -/
def TauCeti.koszulBicharUnits : AddChar ι (AddChar ι Rˣ) where
  toFun j :=
    { toFun := fun i ↦ Units.map (Int.castRingHom R : ℤ →* R) ((-1 : ℤˣ) ^ (j * i))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun i k ↦ by simp [mul_add, uzpow_add] }
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' j k := by ext; simp [add_mul, uzpow_add]

/-- Crossing degrees `j` and `i` contributes the sign `(-1)^(j * i)`, as a unit. -/
@[simp] theorem TauCeti.koszulBicharUnits_apply (j i : ι) :
    TauCeti.koszulBicharUnits R j i =
      Units.map (Int.castRingHom R : ℤ →* R) ((-1 : ℤˣ) ^ (j * i)) := (rfl)

/-- The Koszul bicharacter with values in the ground ring: `koszulBicharUnits`, composed with the
inclusion of the units. -/
def TauCeti.koszulBichar : AddChar ι (AddChar ι R) :=
  (AddChar.toMonoidHomMulEquiv.symm.toMonoidHom.comp
    ((MonoidHom.compHom (Units.coeHom R)).comp
      AddChar.toMonoidHomMulEquiv.toMonoidHom)).compAddChar (TauCeti.koszulBicharUnits R)

/-- Crossing degrees `j` and `i` contributes the sign `(-1)^(j * i)`. -/
@[simp] theorem TauCeti.koszulBichar_apply (j i : ι) :
    TauCeti.koszulBichar R j i = (((-1 : ℤˣ) ^ (j * i)).val : R) := (rfl)

/-- The two forms of the Koszul bicharacter have the same values in the ground ring. -/
theorem TauCeti.val_koszulBicharUnits (j i : ι) :
    (TauCeti.koszulBicharUnits R j i : R) = TauCeti.koszulBichar R j i := (rfl)

/-- The Koszul bicharacter is symmetric. -/
theorem TauCeti.koszulBichar_comm (j i : ι) :
    TauCeti.koszulBichar R j i = TauCeti.koszulBichar R i j := by
  rw [koszulBichar_apply, koszulBichar_apply, mul_comm]

/-- The values of the Koszul bicharacter are signs, so their squares are `1`. -/
theorem TauCeti.koszulBichar_apply_mul_self (j i : ι) :
    TauCeti.koszulBichar R j i * TauCeti.koszulBichar R j i = 1 := by
  simp [← Int.cast_mul, ← Units.val_mul]

/-- Elements of even degree give no sign. -/
theorem TauCeti.koszulBichar_two_mul (j : ι) : TauCeti.koszulBichar R (2 * j) = 1 := by
  ext i
  rw [two_mul, AddChar.map_add_eq_mul, mul_apply, koszulBichar_apply_mul_self, one_apply]

/-- The Koszul bicharacter is its own inverse. -/
@[simp] theorem TauCeti.koszulBichar_mul_self :
    TauCeti.koszulBichar R * TauCeti.koszulBichar R = (1 : AddChar ι (AddChar ι R)) := by
  ext j i
  exact koszulBichar_apply_mul_self R j i
