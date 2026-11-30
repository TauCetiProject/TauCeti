/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Evaluation of additive functors as modules

Given a preadditive category `D`, an object `X : D`, and a ring homomorphism `φ : R →+* End X`
into the endomorphism ring of `X`, evaluating an additive functor `F : D ⥤+ AddCommGrpCat.{w}` at
`X` yields an `R`-module via `r • x = F(φ r)(x)` (`TauCeti.additiveFunctorEvaluationFunctor`).
Each natural transformation `θ : F ⟶ G` is `R`-linear at `X` by naturality.

For instance, when `C` is a full subcategory of `ModuleCat R` containing the regular module `R`,
right multiplication `R →+* End (op R)` equips `F.obj (op R)` for any `F : ModCat C` (and in
particular any finitely presented functor `F : mod C`) with an `R`-module structure.

## Main definitions

* `TauCeti.additiveFunctorEvaluationFunctor`: evaluation at `X` as a functor
  `(D ⥤+ AddCommGrpCat.{w}) ⥤ ModuleCat.{w} R`, induced by `φ : R →+* End X`.
* `TauCeti.additiveFunctorEvaluationFunctorCompForgetIso`: forgetting the `R`-module structure
  recovers evaluation of the underlying functor at `X`.

## Main results

* `TauCeti.additiveFunctorEvaluationFunctorCompForgetIso_hom_app_smul`: the scalar action under
  the forgetful comparison is `F.obj.map (φ r).asHom`.
* `TauCeti.additiveFunctorEvaluationFunctorCompForgetIso_hom_app_map`: morphisms act under the
  forgetful comparison through their component at `X`.
-/

public section

namespace TauCeti

open CategoryTheory

universe w v u u'

/-- **Evaluation of additive functors as `R`-modules.** Given `φ : R →+* End X`, an additive
functor `F : D ⥤+ AddCommGrpCat.{w}` evaluates at `X` to an `R`-module with scalar action
`r • x = F(φ r)(x)`. -/
noncomputable def additiveFunctorEvaluationFunctor {D : Type u} [Category.{v} D]
    [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X) :
    (D ⥤+ AddCommGrpCat.{w}) ⥤ ModuleCat.{w} R where
  obj F := ModuleCat.mkOfSMul ((F.obj.mapEndRingHom X).comp φ)
  map {F G} θ := ModuleCat.homMk (θ.hom.app X) fun r ↦ by
    ext x
    simp only [ModuleCat.mkOfSMul_smul, RingHom.comp_apply, Functor.mapEndRingHom_apply_asHom]
    exact (NatTrans.naturality_apply θ.hom (φ r).asHom x).symm
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the `R`-module structure on `TauCeti.additiveFunctorEvaluationFunctor φ` recovers
evaluation of the underlying functor at `X`. -/
noncomputable def additiveFunctorEvaluationFunctorCompForgetIso {D : Type u} [Category.{v} D]
    [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X) :
    additiveFunctorEvaluationFunctor.{w} φ ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅
      AdditiveFunctor.forget D AddCommGrpCat.{w} ⋙ (evaluation D AddCommGrpCat.{w}).obj X :=
  NatIso.ofComponents (fun _ ↦ AddEquiv.toAddCommGrpIso (AddEquiv.refl _))
    fun _ ↦ AddCommGrpCat.ext fun _ ↦
      -- `ModuleCat.mkOfSMul` reduces definitionally to the carrier `F.obj.obj X`, and Mathlib
      -- provides no lemma collapsing `forget₂` and `AddEquiv.toAddCommGrpIso (AddEquiv.refl _)`
      -- across `ModuleCat.mkOfSMul`.
      rfl

noncomputable instance {D : Type u} [Category.{v} D] [Preadditive D] {X : D} {R : Type u'}
    [Ring R] (φ : R →+* End X) : (additiveFunctorEvaluationFunctor.{w} φ).Additive :=
  have : (additiveFunctorEvaluationFunctor.{w} φ ⋙
      forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).Additive :=
    Functor.additive_of_iso (additiveFunctorEvaluationFunctorCompForgetIso.{w} φ).symm
  Functor.additive_of_comp_faithful
    (additiveFunctorEvaluationFunctor.{w} φ) (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})

private theorem additiveFunctorEvaluationFunctorCompForgetIso_hom_app_apply
    {D : Type u} [Category.{v} D] [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X)
    (F : D ⥤+ AddCommGrpCat.{w})
    (x : (additiveFunctorEvaluationFunctor.{w} φ).obj F) :
    dsimp% (additiveFunctorEvaluationFunctorCompForgetIso.{w} φ).hom.app F x = x := by
  simp only [additiveFunctorEvaluationFunctorCompForgetIso, NatIso.ofComponents_hom_app]
  -- `AddEquiv.toAddCommGrpIso (AddEquiv.refl _)` takes `AddCommGrpCat.of`, which matches the
  -- underlying `AddCommGrpCat` of `ModuleCat.mkOfSMul _` only definitionally.
  rfl

/-- Under `TauCeti.additiveFunctorEvaluationFunctorCompForgetIso`, scalar multiplication by `r : R`
acts as `F.obj.map (φ r).asHom`. -/
@[simp]
theorem additiveFunctorEvaluationFunctorCompForgetIso_hom_app_smul {D : Type u} [Category.{v} D]
    [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X)
    (F : D ⥤+ AddCommGrpCat.{w}) (r : R)
    (x : (additiveFunctorEvaluationFunctor.{w} φ).obj F) :
    dsimp% (additiveFunctorEvaluationFunctorCompForgetIso.{w} φ).hom.app F (r • x) =
      (F.obj.map (φ r).asHom).hom
        ((additiveFunctorEvaluationFunctorCompForgetIso.{w} φ).hom.app F x) := by
  rw [additiveFunctorEvaluationFunctorCompForgetIso_hom_app_apply,
    additiveFunctorEvaluationFunctorCompForgetIso_hom_app_apply]
  refine (ModuleCat.mkOfSMul'_smul ((F.obj.mapEndRingHom X).comp φ) r x).trans ?_
  simp only [RingHom.comp_apply, Functor.mapEndRingHom_apply_asHom]
  -- `ConcreteCategory.hom` on `AddCommGrpCat` reduces definitionally to `AddCommGrpCat.Hom.hom`.
  rfl

/-- Under `TauCeti.additiveFunctorEvaluationFunctorCompForgetIso`, a natural transformation
`θ : F ⟶ G` acts by its component `(θ.hom.app X).hom`. -/
@[simp]
theorem additiveFunctorEvaluationFunctorCompForgetIso_hom_app_map {D : Type u} [Category.{v} D]
    [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X)
    {F G : D ⥤+ AddCommGrpCat.{w}} (θ : F ⟶ G)
    (x : (additiveFunctorEvaluationFunctor.{w} φ).obj F) :
    dsimp% (additiveFunctorEvaluationFunctorCompForgetIso.{w} φ).hom.app G
        (((additiveFunctorEvaluationFunctor.{w} φ).map θ).hom x) =
      (θ.hom.app X).hom
        ((additiveFunctorEvaluationFunctorCompForgetIso.{w} φ).hom.app F x) :=
  NatTrans.naturality_apply (additiveFunctorEvaluationFunctorCompForgetIso.{w} φ).hom θ x

end TauCeti
