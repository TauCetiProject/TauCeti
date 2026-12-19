/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.Algebra.Ring.NegOnePow

/-!
# The Koszul bicharacter on the integers

`TauCeti.koszulBichar` expresses the sign for interchanging two homogeneous factors
as a multiplicative character in each degree.
-/

public section

namespace TauCeti

/-- The Koszul bicharacter on integer degrees with values in the ground ring. -/
def koszulBichar (R : Type*) [CommRing R] : AddChar ℤ (AddChar ℤ R) :=
  let ψ : AddChar ℤ R :=
    { toFun := negOnePowCast R
      map_zero_eq_one' := negOnePowCast_zero
      map_add_eq_mul' := negOnePowCast_add }
  { toFun := ψ.mulShift
    map_zero_eq_one' := ψ.mulShift_zero
    map_add_eq_mul' := fun j k ↦ (ψ.mulShift_mul j k).symm }

/-- Crossing degrees `j` and `i` contributes the sign `(-1)^(j * i)`. -/
@[simp] theorem koszulBichar_apply (R : Type*) [CommRing R] (j i : ℤ) :
    koszulBichar R j i = negOnePowCast R (j * i) := by
  simp only [koszulBichar, AddChar.coe_mk, AddChar.mulShift_apply]

end TauCeti
