/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Points of a monoid object with values in isomorphic objects

In a Cartesian monoidal category the morphisms `X ⟶ M` into a monoid object `M` form a monoid.
Mathlib's `CategoryTheory.Hom.mulEquivCongrRight` shows that an isomorphism of monoid objects
`M ≅ N` induces an isomorphism between these monoids. This file has the companion for the source: an
isomorphism `X ≅ Y` induces an isomorphism between the monoids `X ⟶ M` and `Y ⟶ M`. It also
evaluates `CategoryTheory.Hom.mulEquivCongrRight` in both directions as composition.

## Main definitions

* `CategoryTheory.Hom.mulEquivCongrLeft e M`: the isomorphism from `X ⟶ M` to `Y ⟶ M` given by
  composition with the inverse of `e : X ≅ Y`. Its additive form is
  `CategoryTheory.Hom.addEquivCongrLeft`.

## Main results

* `CategoryTheory.Hom.mulEquivCongrRight_apply_eq_comp` and
  `CategoryTheory.Hom.mulEquivCongrRight_symm_apply_eq_comp`: the isomorphism induced by `e : M ≅ N`
  is composition with `e.hom`, and its inverse is composition with `e.inv`. The additive forms are
  `CategoryTheory.Hom.addEquivCongrRight_apply_eq_comp` and
  `CategoryTheory.Hom.addEquivCongrRight_symm_apply_eq_comp`.
-/

public section

open CategoryTheory
open scoped MonObj AddMonObj

namespace CategoryTheory.Hom

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {X Y : C} (e : X ≅ Y) (M : C)

/-- An isomorphism `X ≅ Y` induces an isomorphism between the monoids of points of a monoid object
with values in `X` and in `Y`, by composition with its inverse. -/
@[to_additive /-- An isomorphism `X ≅ Y` induces an isomorphism between the additive monoids of
points of an additive monoid object with values in `X` and in `Y`, by composition with its
inverse. -/]
def mulEquivCongrLeft [MonObj M] : (X ⟶ M) ≃* (Y ⟶ M) :=
  ((yonedaMonObj M).mapIso e.symm.op).monCatIsoToMulEquiv

/-- `mulEquivCongrLeft e M` sends a point `x : X ⟶ M` to `e.inv ≫ x`. -/
@[to_additive (attr := simp) /-- `addEquivCongrLeft e M` sends a point `x : X ⟶ M` to
`e.inv ≫ x`. -/]
theorem mulEquivCongrLeft_apply [MonObj M] (x : X ⟶ M) : mulEquivCongrLeft e M x = e.inv ≫ x :=
  -- by definition of `yonedaMonObj M`, since `yonedaMonObj_map_hom_apply` has no additive form
  (rfl)

/-- The inverse of `mulEquivCongrLeft e M` sends a point `y : Y ⟶ M` to `e.hom ≫ y`. -/
@[to_additive (attr := simp) /-- The inverse of `addEquivCongrLeft e M` sends a point `y : Y ⟶ M` to
`e.hom ≫ y`. -/]
theorem mulEquivCongrLeft_symm_apply [MonObj M] (y : Y ⟶ M) :
    (mulEquivCongrLeft e M).symm y = e.hom ≫ y :=
  -- by definition of `yonedaMonObj M`, since `yonedaMonObj_map_hom_apply` has no additive form
  (rfl)

section Right

variable {X : C} {M N : C} [MonObj M] [MonObj N] (e : M ≅ N) [IsMonHom e.hom]

/-- `mulEquivCongrRight e X` sends a point `x : X ⟶ M` to `x ≫ e.hom`. -/
@[to_additive (attr := simp) /-- `addEquivCongrRight e X` sends a point `x : X ⟶ M` to
`x ≫ e.hom`. -/]
theorem mulEquivCongrRight_apply_eq_comp (x : X ⟶ M) : mulEquivCongrRight e X x = x ≫ e.hom :=
  -- Mathlib's `mulEquivCongrRight_apply` is stated on the carrier of a `MonCat` object, so it does
  -- not rewrite a morphism `x : X ⟶ M`.
  (mulEquivCongrRight_apply e X x).trans <|
    (DFunLike.congr_fun (MonCat.hom_ofHom _) x).trans (IsMonHom.monoidHom_apply e.hom X x)

/-- The inverse of `mulEquivCongrRight e X` sends a point `y : X ⟶ N` to `y ≫ e.inv`. -/
@[to_additive (attr := simp) /-- The inverse of `addEquivCongrRight e X` sends a point `y : X ⟶ N`
to `y ≫ e.inv`. -/]
theorem mulEquivCongrRight_symm_apply_eq_comp (y : X ⟶ N) :
    (mulEquivCongrRight e X).symm y = y ≫ e.inv :=
  -- as above, Mathlib's `mulEquivCongrRight_symm_apply` is about the carrier of a `MonCat` object
  (mulEquivCongrRight_symm_apply e X y).trans <|
    (DFunLike.congr_fun (MonCat.hom_ofHom _) y).trans (IsMonHom.monoidHom_apply e.inv X y)

end Right

end CategoryTheory.Hom
