/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import TauCeti.GroupTheory.Divisible.Basic

/-!
# The additive units functor on commutative rings

This file defines `CommRingCat.additiveUnits`, the functor `CommRingCat.{u} ⥤ AddCommGrpCat.{u}`
sending a commutative ring `R` to its group of units written additively (`Additive Rˣ`).
It is defined by composing `forget₂ CommRingCat CommMonCat`, `CommMonCat.units`, and
`commGroupAddCommGroupEquivalence.functor`, so it is a right adjoint and preserves limits.
If `Rˣ` is `ℕ`-rootable, then `additiveUnits.obj R` is `ℕ`-divisible
(`CommRingCat.instIsDivisibleByNatAdditiveUnits`, from `Additive.instIsDivisibleByNat`).
The canonical additive equivalence `CommRingCat.additiveUnitsEquiv` identifies `Additive Rˣ`
with `CommRingCat.additiveUnits.obj R` (`CommRingCat.toMul_additiveUnitsEquiv`,
`CommRingCat.toMul_additiveUnitsEquiv_symm`, `CommRingCat.additiveUnits_map_additiveUnitsEquiv`).

## References

* https://github.com/TauCetiProject/TauCeti/pull/52087 (weiwensangsang):
  the divisibility instance is adapted from it.
-/

public section

open CategoryTheory

universe u

namespace CommRingCat

/-- Forgetting a commutative ring homomorphism to a multiplicative homomorphism. -/
@[simp] theorem hom_forget₂_map {R S : CommRingCat.{u}} (f : R ⟶ S) :
    ((forget₂ CommRingCat CommMonCat).map f).hom = f.hom.toMonoidHom := rfl

/-- The functor from commutative rings to their groups of units, written additively. -/
abbrev additiveUnits : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor

/-- On elements, `CommRingCat.additiveUnits.map f` acts via `Units.map f.hom.toMonoidHom`. -/
theorem additiveUnits_map_apply {R S : CommRingCat.{u}} (f : R ⟶ S) (x : additiveUnits.obj R) :
    Additive.toMul ((additiveUnits.map f).hom x) =
      Units.map f.hom.toMonoidHom (Additive.toMul x) :=
  rfl

/-- The canonical additive equivalence `Additive Rˣ ≃+ CommRingCat.additiveUnits.obj R`. -/
def additiveUnitsEquiv (R : CommRingCat.{u}) : Additive Rˣ ≃+ additiveUnits.obj R :=
  AddEquiv.refl _

/-- Applying `Additive.toMul` after `additiveUnitsEquiv R` recovers `Additive.toMul`. -/
theorem toMul_additiveUnitsEquiv (R : CommRingCat.{u}) (x : Additive Rˣ) :
    (Additive.toMul (additiveUnitsEquiv R x) : Rˣ) = Additive.toMul x := by
  rfl

/-- Applying `Additive.toMul` after `(additiveUnitsEquiv R).symm` recovers `Additive.toMul`. -/
theorem toMul_additiveUnitsEquiv_symm (R : CommRingCat.{u}) (x : additiveUnits.obj R) :
    Additive.toMul ((additiveUnitsEquiv R).symm x) = (Additive.toMul x : Rˣ) := by
  rfl

/-- `CommRingCat.additiveUnits.map f` corresponds under `additiveUnitsEquiv` to `Units.map`. -/
theorem additiveUnits_map_additiveUnitsEquiv {R S : CommRingCat.{u}} (f : R ⟶ S) (u : Rˣ) :
    additiveUnits.map f (additiveUnitsEquiv R (Additive.ofMul u)) =
      additiveUnitsEquiv S (Additive.ofMul (Units.map f.hom.toMonoidHom u)) := by
  rfl

/-- If `Rˣ` is `ℕ`-rootable, then `CommRingCat.additiveUnits.obj R` is `ℕ`-divisible. -/
instance instIsDivisibleByNatAdditiveUnits (R : CommRingCat.{u}) [IsRootableBy Rˣ ℕ] :
    IsDivisibleBy (additiveUnits.obj R) ℕ :=
  inferInstanceAs (IsDivisibleBy (Additive Rˣ) ℕ)

end CommRingCat
