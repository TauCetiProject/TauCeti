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

universe v u w

namespace RingHom

variable {E : Type u} {k : Type w} [CommRing E] [CommRing k] (f : E →+* k)

/-- The restricted `E`-algebra structure on `(AlgCat.restrictScalars f).obj A` has scalar map
`algebraMap k A ∘ f`. -/
@[simp]
theorem algCatRestrictScalars_algebraMap (A : AlgCat.{v} k) (r : E) :
    algebraMap E ((AlgCat.restrictScalars.{v} f).obj A) r = algebraMap k A (f r) :=
  rfl

/-- Scalar multiplication on `(AlgCat.restrictScalars f).obj A` acts via `f`. -/
theorem algCatRestrictScalars_smul (A : AlgCat.{v} k) (c : E) (y : A) :
    @SMul.smul E ((AlgCat.restrictScalars.{v} f).obj A) _ c y = f c • y :=
  rfl

/-- Restricting scalars on `AlgCat` does not change the underlying additive commutative group. -/
noncomputable def algCatRestrictScalarsForgetAddCommGrpIso :
    AlgCat.restrictScalars.{v} f ⋙
        (forget₂ (AlgCat.{v} E) (ModuleCat.{v} E) ⋙
          forget₂ (ModuleCat.{v} E) AddCommGrpCat.{v}) ≅
      forget₂ (AlgCat.{v} k) (ModuleCat.{v} k) ⋙
        forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v} :=
  NatIso.ofComponents
    (fun A ↦ (AddEquiv.refl A).toAddCommGrpIso)
    fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)

/-- The forward component of `f.algCatRestrictScalarsForgetAddCommGrpIso` acts as the identity. -/
@[simp]
theorem algCatRestrictScalarsForgetAddCommGrpIso_hom_app_apply (A : AlgCat.{v} k) (x : A) :
    (f.algCatRestrictScalarsForgetAddCommGrpIso.{v}.hom.app A) x = x :=
  (rfl)

/-- The inverse component of `f.algCatRestrictScalarsForgetAddCommGrpIso` acts as the identity. -/
@[simp]
theorem algCatRestrictScalarsForgetAddCommGrpIso_inv_app_apply (A : AlgCat.{v} k) (x : A) :
    (f.algCatRestrictScalarsForgetAddCommGrpIso.{v}.inv.app A) x = x :=
  (rfl)

end RingHom
