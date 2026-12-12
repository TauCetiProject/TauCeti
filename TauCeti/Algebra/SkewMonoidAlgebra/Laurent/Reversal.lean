/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.Reversal

/-!
# Reversal of skew Laurent operators

Inverting the generator of the coefficient action identifies the two skew Laurent operator
semirings by negating all exponents. The equivalence `SkewMonoidAlgebra.invReverse`
sends the original shift `shiftUnit R` to the inverse shift for the reversed action.
Its coefficient formula lets one reflect the Newton polygon of an operator.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

variable (R : Type*) [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "D" => SkewMonoidAlgebra R (Multiplicative ℤ)
local notation "reverseAction" =>
  MulSemiringAction.compHom R (invMonoidHom (α := Multiplicative ℤ))
local notation "reverseSemiring" => @instSemiring R (Multiplicative ℤ) _ _ reverseAction

/-- Reversal sends each integer power of the shift to the same power of the inverse shift
for the reversed action. -/
@[simp↓]
theorem invReverse_shiftUnit_zpow (n : ℤ) :
    invReverse R (↑(shiftUnit R ^ n) : D) =
      letI : Semiring D := reverseSemiring
      (↑((@shiftUnit R _ reverseAction)⁻¹ ^ n) : D) := by
  simp only [inv_zpow', coe_shiftUnit_zpow, invReverse_single, ofAdd_neg]

/-- Reversal sends the shift to the inverse shift for the reversed action. -/
@[simp↓]
theorem invReverse_shiftUnit :
    invReverse R (shiftUnit R : D) =
      letI : Semiring D := reverseSemiring
      (↑((@shiftUnit R _ reverseAction)⁻¹) : D) := by
  simpa only [zpow_one] using invReverse_shiftUnit_zpow R 1

end SkewMonoidAlgebra
