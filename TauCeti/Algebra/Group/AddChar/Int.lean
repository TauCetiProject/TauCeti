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
sign for interchanging two homogeneous factors as a multiplicative character in each degree.
-/

public section

variable (R : Type*) [CommRing R] {ι : Type*} [CommSemiring ι] [Module ι (Additive ℤˣ)]

/-- The Koszul bicharacter with values in the ground ring. -/
def TauCeti.koszulBichar : AddChar ι (AddChar ι R) where
  toFun j :=
    { toFun := fun i ↦ (((-1 : ℤˣ) ^ (j * i)).val : R)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun i k ↦ by simp [mul_add, uzpow_add] }
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' j k := by ext; simp [add_mul, uzpow_add]

/-- Crossing degrees `j` and `i` contributes the sign `(-1)^(j * i)`. -/
@[simp] theorem TauCeti.koszulBichar_apply (j i : ι) :
    TauCeti.koszulBichar R j i = (((-1 : ℤˣ) ^ (j * i)).val : R) := (rfl)
