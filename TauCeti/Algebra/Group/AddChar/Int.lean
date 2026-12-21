/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Bilinear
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
  AddChar.zpowBichar (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (-1 : Rˣ)

/-- Crossing degrees `j` and `i` contributes the sign `(-1)^(j * i)`. -/
@[simp] theorem koszulBichar_apply (R : Type*) [CommRing R] (j i : ℤ) :
    koszulBichar R j i = negOnePowCast R (j * i) := by
  rw [koszulBichar, AddChar.zpowBichar_apply, AddMonoidHom.mul_apply,
    val_neg_one_zpow_eq_negOnePowCast]

end TauCeti
