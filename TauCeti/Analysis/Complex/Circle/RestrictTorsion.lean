/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Torsion
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Circle-valued homomorphisms from torsion monoids

For a torsion monoid `G`, each value of a homomorphism `G →* ℂˣ` has finite order
and therefore norm one. `MonoidHom.restrictToCircle` uses this to give a circle-valued
character. The multiplicative equivalence `MonoidHom.restrictToCircleMulEquiv` identifies
these two character groups, in particular for the unit group of a finite ring.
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

/-- Restricting complex unit characters of a torsion monoid to the circle is a
multiplicative equivalence. The inverse composes with the inclusion into complex units. -/
def restrictToCircleMulEquiv (h : IsMulTorsion G) : (G →* ℂˣ) ≃* (G →* Circle) where
  toFun := fun f ↦ f.restrictToCircle h
  invFun := Circle.toUnits.comp
  left_inv := fun f ↦ MonoidHom.ext fun u ↦ Units.ext (by
    simp only [MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0,
      MonoidHom.coe_restrictToCircle_apply])
  right_inv := fun f ↦ MonoidHom.ext fun u ↦ Circle.ext (by
    simp only [MonoidHom.coe_restrictToCircle_apply, MonoidHom.comp_apply,
      Circle.toUnits_apply, Units.val_mk0])
  map_mul' := fun f g ↦ MonoidHom.ext fun u ↦ Circle.ext (by
    simp only [MonoidHom.coe_restrictToCircle_apply, _root_.mul_apply, Units.val_mul,
      Circle.coe_mul])

/-- The forward map restricts the codomain to the circle. -/
@[simp] theorem restrictToCircleMulEquiv_apply (h : IsMulTorsion G) (f : G →* ℂˣ) :
    restrictToCircleMulEquiv h f = f.restrictToCircle h := (rfl)

/-- The inverse views a circle-valued character as a complex unit character. -/
@[simp] theorem restrictToCircleMulEquiv_symm_apply (h : IsMulTorsion G) (f : G →* Circle) :
    (restrictToCircleMulEquiv h).symm f = Circle.toUnits.comp f := (rfl)

end MonoidHom
