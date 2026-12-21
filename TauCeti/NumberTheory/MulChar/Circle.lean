/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Circle-valued multiplicative characters

For a commutative monoid with torsion unit group, complex multiplicative characters are
equivalent to circle-valued homomorphisms on units. The equivalence refines Mathlib's
`MulChar.mulEquivToUnitHom` using `IsOfFinOrder.norm_eq_one` for the character values.

A finite family of circle-valued homomorphisms `ψ_i` on the units of commutative monoids `M_i`
gives the multiplicative character `x ↦ ∏_i ψ_i(x_i)` of `∏_i M_i` (`MulChar.circlePiCoprod`).
-/

public noncomputable section

namespace MulChar

variable {R : Type*} [CommMonoid R]

/-- For a torsion unit group, restricting a complex multiplicative character to the units
gives a circle-valued homomorphism. The inverse extends it by zero off the units. -/
def mulEquivToCircleValuedHom (h : IsMulTorsion Rˣ) : MulChar R ℂ ≃* (Rˣ →* Circle) :=
  let restrict (f : Rˣ →* ℂˣ) : Rˣ →* Circle :=
    let g := (Units.coeHom ℂ).comp f
    g.codRestrict (Submonoid.unitSphere ℂ) fun u ↦
      mem_sphere_zero_iff_norm.2 (g.isOfFinOrder (h u)).norm_eq_one
  have hval (f : Rˣ →* ℂˣ) (u : Rˣ) : (restrict f u : ℂ) = (f u : ℂ) := rfl
  mulEquivToUnitHom.trans
    { toFun := restrict
      invFun := Circle.toUnits.comp
      left_inv := fun f ↦ MonoidHom.ext fun u ↦ Units.ext (by
        simp only [MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0, hval])
      right_inv := fun f ↦ MonoidHom.ext fun u ↦ Circle.ext (by
        simp only [hval, MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0])
      map_mul' := fun f g ↦ MonoidHom.ext fun u ↦ Circle.ext (by
        simp only [hval, _root_.mul_apply, Units.val_mul, Circle.coe_mul]) }

/-- On a unit, the circle-valued character has the original complex value. -/
@[simp] theorem coe_mulEquivToCircleValuedHom_apply (h : IsMulTorsion Rˣ)
    (χ : MulChar R ℂ) (u : Rˣ) : (mulEquivToCircleValuedHom h χ u : ℂ) = χ u := (rfl)

/-- The extension by zero agrees with the original circle-valued homomorphism on units. -/
@[simp] theorem mulEquivToCircleValuedHom_symm_apply_coe (h : IsMulTorsion Rˣ)
    (χ : Rˣ →* Circle) (u : Rˣ) :
    (mulEquivToCircleValuedHom h).symm χ u = (χ u : ℂ) := by
  rw [← coe_mulEquivToCircleValuedHom_apply h, MulEquiv.apply_symm_apply]

section PiCoprod

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, CommMonoid (M i)]

/-- The multiplicative character `x ↦ ∏_i ψ_i(x_i)` of `∏_i M_i` defined by a finite family of
circle-valued homomorphisms `ψ_i` on the units of the `M_i`, `0` on the elements that are not
invertible. -/
def circlePiCoprod (ψ : ∀ i, (M i)ˣ →* Circle) : MulChar (∀ i, M i) ℂ :=
  ofUnitHom <| (∏ i, (Circle.toUnits.comp (ψ i)).comp (Pi.evalMonoidHom _ i)).comp
    MulEquiv.piUnits.toMonoidHom

/-- On a unit `x` of `∏_i M_i`, the character is `∏_i ψ_i(x_i)`. -/
@[simp]
theorem circlePiCoprod_apply_units (ψ : ∀ i, (M i)ˣ →* Circle) (x : (∀ i, M i)ˣ) :
    circlePiCoprod ψ x = ∏ i, (ψ i (MulEquiv.piUnits x i) : ℂ) := by
  simp [circlePiCoprod, FunLike.coe_prod, Finset.prod_apply, Units.coe_prod]

end PiCoprod

end MulChar
