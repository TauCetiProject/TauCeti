/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Restriction of scalars for algebra categories

Helper lemmas and the forgetful-functor comparison isomorphism for Mathlib's
`AlgCat.restrictScalars`.

## Main declarations

* `RingHom.algCatRestrictScalars_algebraMap` and `RingHom.algCatRestrictScalars_smul`: scalar map
  and scalar multiplication on `(AlgCat.restrictScalars f).obj A` act via `f`.
* `RingHom.algCatRestrictScalarsForgetAddCommGrpIso`: natural isomorphism showing that restricting
  scalars on `AlgCat` along `f : E →+* k` does not change the underlying additive commutative group,
  together with `@[simp]` elementwise evaluation lemmas
  `RingHom.algCatRestrictScalarsForgetAddCommGrpIso_hom_app_apply` and
  `RingHom.algCatRestrictScalarsForgetAddCommGrpIso_inv_app_apply`.
-/

public section

open CategoryTheory

universe u

namespace RingHom

variable {E k : Type u} [CommRing E] [CommRing k] (f : E →+* k)

/-- The restricted `E`-algebra structure on `(AlgCat.restrictScalars f).obj A` has scalar map
`algebraMap k A ∘ f`. -/
@[simp]
theorem algCatRestrictScalars_algebraMap (A : AlgCat.{u} k) (r : E) :
    algebraMap E ((AlgCat.restrictScalars.{u} f).obj A) r = algebraMap k A (f r) :=
  rfl

/-- Scalar multiplication on `(AlgCat.restrictScalars f).obj A` acts via `f`. -/
theorem algCatRestrictScalars_smul (A : AlgCat.{u} k) (c : E) (y : A) :
    @SMul.smul E ((AlgCat.restrictScalars.{u} f).obj A) _ c y = f c • y :=
  rfl

/-- Restricting scalars on `AlgCat` does not change the underlying additive commutative group. -/
noncomputable def algCatRestrictScalarsForgetAddCommGrpIso :
    AlgCat.restrictScalars.{u} f ⋙
        (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
          forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}) ≅
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k) ⋙
        forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} :=
  NatIso.ofComponents
    (fun A ↦ (AddEquiv.refl A).toAddCommGrpIso)
    fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)

/-- The forward component of `f.algCatRestrictScalarsForgetAddCommGrpIso` acts as the identity. -/
@[simp]
theorem algCatRestrictScalarsForgetAddCommGrpIso_hom_app_apply (A : AlgCat.{u} k) (x : A) :
    (f.algCatRestrictScalarsForgetAddCommGrpIso.hom.app A) x = x :=
  (rfl)

/-- The inverse component of `f.algCatRestrictScalarsForgetAddCommGrpIso` acts as the identity. -/
@[simp]
theorem algCatRestrictScalarsForgetAddCommGrpIso_inv_app_apply (A : AlgCat.{u} k) (x : A) :
    (f.algCatRestrictScalarsForgetAddCommGrpIso.inv.app A) x = x :=
  (rfl)

end RingHom
