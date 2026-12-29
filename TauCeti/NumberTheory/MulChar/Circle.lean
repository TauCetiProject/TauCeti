/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.RestrictTorsion
public import Mathlib.NumberTheory.MulChar.Basic

/-!
# Circle-valued multiplicative characters

For a commutative monoid with torsion unit group, complex multiplicative characters are
equivalent to circle-valued homomorphisms on units. The equivalence refines Mathlib's
`MulChar.mulEquivToUnitHom` using `MonoidHom.restrictToCircleMulEquiv`.
-/

public noncomputable section

namespace MulChar

variable {R : Type*} [CommMonoid R]

/-- For a torsion unit group, restricting a complex multiplicative character to the units
gives a circle-valued homomorphism. The inverse extends it by zero off the units. -/
def mulEquivToCircleValuedHom (h : IsMulTorsion Rˣ) : MulChar R ℂ ≃* (Rˣ →* Circle) :=
  mulEquivToUnitHom.trans (MonoidHom.restrictToCircleMulEquiv h)

/-- On a unit, the circle-valued character has the original complex value. -/
@[simp] theorem coe_mulEquivToCircleValuedHom_apply (h : IsMulTorsion Rˣ)
    (χ : MulChar R ℂ) (u : Rˣ) : (mulEquivToCircleValuedHom h χ u : ℂ) = χ u := by
  rw [mulEquivToCircleValuedHom, MulEquiv.trans_apply, MonoidHom.restrictToCircleMulEquiv_apply,
    MonoidHom.coe_restrictToCircle_apply, mulEquivToUnitHom_apply, coe_equivToUnitHom]

/-- The extension by zero agrees with the original circle-valued homomorphism on units. -/
@[simp] theorem mulEquivToCircleValuedHom_symm_apply_coe (h : IsMulTorsion Rˣ)
    (χ : Rˣ →* Circle) (u : Rˣ) :
    (mulEquivToCircleValuedHom h).symm χ u = (χ u : ℂ) := by
  rw [← coe_mulEquivToCircleValuedHom_apply h, MulEquiv.apply_symm_apply]

end MulChar
