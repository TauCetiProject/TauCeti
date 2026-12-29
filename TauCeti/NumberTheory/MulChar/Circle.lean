/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Circle-valued multiplicative characters

For a commutative monoid with torsion unit group, complex multiplicative characters are
equivalent to circle-valued homomorphisms on units. The equivalence refines Mathlib's
`MulChar.mulEquivToUnitHom` using `IsOfFinOrder.norm_eq_one` for the character values.
-/

public noncomputable section

namespace MonoidHom

variable {G : Type*} [Monoid G]

/-- A complex unit character of a torsion monoid takes values in the unit circle. -/
def restrictToCircle (f : G →* ℂˣ) (h : IsMulTorsion G) : G →* Circle :=
  let g := (Units.coeHom ℂ).comp f
  g.codRestrict (Submonoid.unitSphere ℂ) fun x ↦
    mem_sphere_zero_iff_norm.2 (g.isOfFinOrder (h x)).norm_eq_one

/-- Restricting the codomain preserves the underlying complex value. -/
@[simp] theorem coe_restrictToCircle_apply (f : G →* ℂˣ) (h : IsMulTorsion G) (x : G) :
    (f.restrictToCircle h x : ℂ) = (f x : ℂ) := (rfl)

end MonoidHom

namespace MulChar

variable {R : Type*} [CommMonoid R]

/-- For a torsion unit group, restricting a complex multiplicative character to the units
gives a circle-valued homomorphism. The inverse extends it by zero off the units. -/
def mulEquivToCircleValuedHom (h : IsMulTorsion Rˣ) : MulChar R ℂ ≃* (Rˣ →* Circle) :=
  mulEquivToUnitHom.trans
    { toFun := fun f ↦ f.restrictToCircle h
      invFun := Circle.toUnits.comp
      left_inv := fun f ↦ MonoidHom.ext fun u ↦ Units.ext (by
        simp only [MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0,
          MonoidHom.coe_restrictToCircle_apply])
      right_inv := fun f ↦ MonoidHom.ext fun u ↦ Circle.ext (by
        simp only [MonoidHom.coe_restrictToCircle_apply, MonoidHom.comp_apply,
          Circle.toUnits_apply, Units.val_mk0])
      map_mul' := fun f g ↦ MonoidHom.ext fun u ↦ Circle.ext (by
        simp only [MonoidHom.coe_restrictToCircle_apply, _root_.mul_apply, Units.val_mul,
          Circle.coe_mul]) }

/-- On a unit, the circle-valued character has the original complex value. -/
@[simp] theorem coe_mulEquivToCircleValuedHom_apply (h : IsMulTorsion Rˣ)
    (χ : MulChar R ℂ) (u : Rˣ) : (mulEquivToCircleValuedHom h χ u : ℂ) = χ u := (rfl)

/-- The extension by zero agrees with the original circle-valued homomorphism on units. -/
@[simp] theorem mulEquivToCircleValuedHom_symm_apply_coe (h : IsMulTorsion Rˣ)
    (χ : Rˣ →* Circle) (u : Rˣ) :
    (mulEquivToCircleValuedHom h).symm χ u = (χ u : ℂ) := by
  rw [← coe_mulEquivToCircleValuedHom_apply h, MulEquiv.apply_symm_apply]

end MulChar
