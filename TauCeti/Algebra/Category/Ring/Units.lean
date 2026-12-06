/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.Category.Grp.Adjunctions

/-!
# The additive units functor on commutative rings

This file defines `CommRingCat.additiveUnits`, the functor `CommRingCat.{u} ⥤ AddCommGrpCat.{u}`
sending a commutative ring `R` to its group of units written additively (`Additive Rˣ`).
It is defined by composing `forget₂ CommRingCat CommMonCat`, `CommMonCat.units`, and
`commGroupAddCommGroupEquivalence.functor`, so it is a right adjoint and preserves limits.
It also provides `CommRingCat.instDivisibleByNatAdditiveUnits` (transferring `[RootableBy Rˣ ℕ]`
to `DivisibleBy (additiveUnits.obj R) ℕ`) and `AddCommGrpCat.freeDesc` helpers
`CommRingCat.freeDesc_ofMul_comp_additiveUnits_map` and `CommRingCat.freeDesc_ofMul_eq_add`.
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

/-- If `Rˣ` is `ℕ`-rootable, then `CommRingCat.additiveUnits.obj R` is `ℕ`-divisible. -/
noncomputable instance instDivisibleByNatAdditiveUnits (R : CommRingCat.{u}) [RootableBy Rˣ ℕ] :
    DivisibleBy (additiveUnits.obj R) ℕ where
  div x n := Additive.ofMul (RootableBy.root (A := Rˣ) x.toMul n)
  div_zero x := congrArg Additive.ofMul (RootableBy.root_zero (A := Rˣ) x.toMul)
  div_cancel x hn := congrArg Additive.ofMul (RootableBy.root_cancel (A := Rˣ) x.toMul hn)

/-- If `(g.obj c)ˣ` is `ℕ`-rootable, then `(g ⋙ CommRingCat.additiveUnits).obj c` is
`ℕ`-divisible. -/
noncomputable instance instDivisibleByNatCompAdditiveUnits {C : Type*} [Category* C]
    (g : C ⥤ CommRingCat.{u}) (c : C) [RootableBy (g.obj c)ˣ ℕ] :
    DivisibleBy ((g ⋙ additiveUnits).obj c) ℕ :=
  instDivisibleByNatAdditiveUnits (g.obj c)

/-- Postcomposing `AddCommGrpCat.freeDesc` into `additiveUnits.obj R` with `additiveUnits.map φ`
maps the generator units via `Units.map φ.hom`. -/
theorem freeDesc_ofMul_comp_additiveUnits_map {α : Type u} {R S : CommRingCat.{u}}
    (u : α → Rˣ) (φ : R ⟶ S) :
    AddCommGrpCat.freeDesc (A := additiveUnits.obj R)
        (fun x ↦ Additive.ofMul (α := Rˣ) (u x)) ≫ additiveUnits.map φ =
      AddCommGrpCat.freeDesc (A := additiveUnits.obj S)
        (fun x ↦ Additive.ofMul (α := Sˣ) (Units.map φ.hom (u x))) :=
  (AddCommGrpCat.freeDesc_comp _ _).trans <|
    congrArg (AddCommGrpCat.freeDesc (A := additiveUnits.obj S)) <|
      funext fun x ↦ Additive.toMul.injective <|
        additiveUnits_map_apply φ (Additive.ofMul (u x))

/-- Pointwise multiplication of unit-valued maps on generators corresponds to addition of
`AddCommGrpCat.freeDesc` morphisms into `additiveUnits.obj R`. -/
theorem freeDesc_ofMul_eq_add {α : Type u} {R : CommRingCat.{u}}
    {a b c : α → Rˣ} (h : ∀ x, a x = b x * c x) :
    AddCommGrpCat.freeDesc (A := additiveUnits.obj R)
        (fun x ↦ Additive.ofMul (α := Rˣ) (a x)) =
      AddCommGrpCat.freeDesc (A := additiveUnits.obj R)
        (fun x ↦ Additive.ofMul (α := Rˣ) (b x)) +
      AddCommGrpCat.freeDesc (A := additiveUnits.obj R)
        (fun x ↦ Additive.ofMul (α := Rˣ) (c x)) :=
  (congrArg (AddCommGrpCat.freeDesc (A := additiveUnits.obj R)) <|
    funext fun x ↦ (congrArg (Additive.ofMul (α := Rˣ)) (h x)).trans (ofMul_mul _ _)).trans
    (AddCommGrpCat.freeDesc_add (A := additiveUnits.obj R)
      (fun x ↦ Additive.ofMul (α := Rˣ) (b x)) (fun x ↦ Additive.ofMul (α := Rˣ) (c x)))

end CommRingCat
