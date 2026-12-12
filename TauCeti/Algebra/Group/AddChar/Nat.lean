/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Nat.Hom

/-!
# Bicharacters on the natural numbers

A value at the pair `(1, 1)` determines a multiplicative bicharacter on two copies of
the additive monoid of natural numbers.
-/

public section

namespace AddChar

variable {M : Type*} [CommMonoid M]

/-- The bicharacter on the natural numbers obtained by specifying its value at `(1, 1)`. -/
def natBichar (q : M) : AddChar ℕ (AddChar ℕ M) :=
  toMonoidHomEquiv.symm (powersHom _ (toMonoidHomEquiv.symm (powersHom _ q)))

/-- Evaluation of the natural-number bicharacter raises its parameter to the product of degrees. -/
@[simp]
theorem natBichar_apply (q : M) (j i : ℕ) : natBichar q j i = q ^ (j * i) := by
  simp only [natBichar, toMonoidHomEquiv_symm_apply, powersHom_apply,
    toAdd_ofAdd, pow_eq_nsmul, AddChar.nsmul_apply]
  rw [← pow_mul, Nat.mul_comm]

/-- The parameter one gives the trivial bicharacter. -/
@[simp]
theorem natBichar_one : natBichar (1 : M) = 1 := by
  ext j i
  simp

end AddChar
