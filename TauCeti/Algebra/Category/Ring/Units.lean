/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Ring.Adjunctions

/-!
# The additive units functor on commutative rings

This file defines `CommRingCat.additiveUnits`, the functor `CommRingCat.{u} ⥤ AddCommGrpCat.{u}`
sending a commutative ring `R` to its group of units written additively (`Additive Rˣ`).
It is defined by composing `forget₂ CommRingCat CommMonCat`, `CommMonCat.units`, and
`commGroupAddCommGroupEquivalence.functor`, so it is a right adjoint and preserves limits.
-/

public section

open CategoryTheory

universe u

namespace CommRingCat

/-- The functor from commutative rings to their groups of units, written additively. -/
abbrev additiveUnits : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor

/-- On elements, `CommRingCat.additiveUnits.map f` acts via `Units.map f.hom.toMonoidHom`. -/
theorem additiveUnits_map_apply {R S : CommRingCat.{u}} (f : R ⟶ S) (x : additiveUnits.obj R) :
    Additive.toMul ((additiveUnits.map f).hom x) =
      Units.map f.hom.toMonoidHom (Additive.toMul x) :=
  rfl

end CommRingCat
