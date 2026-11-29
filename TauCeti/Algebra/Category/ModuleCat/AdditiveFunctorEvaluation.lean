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

* `TauCeti.additiveFunctorEvaluationFunctor_obj_smul`: the scalar action is `F.obj.map (φ r).asHom`.
* `TauCeti.additiveFunctorEvaluationFunctor_map_hom_apply`: morphisms act through their
  component at `X`.
* `TauCeti.additiveFunctorEvaluationFunctorCompForgetIso_hom_app_apply`: the forgetful comparison
  leaves elements unchanged.
-/

public section

namespace TauCeti

open CategoryTheory

universe w v u u'

/-- Given `φ : R →+* End X`, the endomorphism ring of `F.obj.obj X` induces an `R`-module
structure on `F.obj.obj X`. This `Module` structure is meant as a local instance. -/
noncomputable abbrev additiveFunctorEvaluationModule {D : Type u} [Category.{v} D] [Preadditive D]
    {X : D} {R : Type u'} [Ring R] (φ : R →+* End X) (F : D ⥤+ AddCommGrpCat.{w}) :
    Module R (F.obj.obj X) :=
  Module.compHom (F.obj.obj X)
    (({ toFun f := f.asHom.hom
        map_one' := rfl
        map_mul' _ _ := rfl
        map_zero' := rfl
        map_add' _ _ := rfl : End (F.obj.obj X) →+* AddMonoid.End (F.obj.obj X) }.comp
      (F.obj.mapEndRingHom X)).comp φ)

/-- Scalar multiplication in `TauCeti.additiveFunctorEvaluationModule` acts by
`F.obj.map (φ r).asHom`. -/
@[simp]
theorem additiveFunctorEvaluationModule_smul {D : Type u} [Category.{v} D] [Preadditive D]
    {X : D} {R : Type u'} [Ring R] (φ : R →+* End X) (F : D ⥤+ AddCommGrpCat.{w})
    (r : R) (x : F.obj.obj X) :
    letI : Module R (F.obj.obj X) := additiveFunctorEvaluationModule φ F
    r • x = (F.obj.map (φ r).asHom).hom x := by
  have h :
      letI : Module R (F.obj.obj X) := additiveFunctorEvaluationModule φ F
      r • x = (F.obj.mapEndRingHom X (φ r)).asHom.hom x :=
    rfl
  rw [h, Functor.mapEndRingHom_apply_asHom]

/-- **Evaluation of additive functors as `R`-modules.** Given `φ : R →+* End X`, an additive
functor `F : D ⥤+ AddCommGrpCat.{w}` evaluates at `X` to an `R`-module with scalar action
`r • x = F(φ r)(x)`. -/
@[expose] noncomputable def additiveFunctorEvaluationFunctor {D : Type u} [Category.{v} D]
    [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X) :
    (D ⥤+ AddCommGrpCat.{w}) ⥤ ModuleCat.{w} R where
  obj F :=
    letI : Module R (F.obj.obj X) := additiveFunctorEvaluationModule φ F
    ModuleCat.of R (F.obj.obj X)
  map {F G} θ :=
    letI : Module R (F.obj.obj X) := additiveFunctorEvaluationModule φ F
    letI : Module R (G.obj.obj X) := additiveFunctorEvaluationModule φ G
    ModuleCat.ofHom (X := F.obj.obj X) (Y := G.obj.obj X)
      { toFun := (θ.hom.app X).hom
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          rw [additiveFunctorEvaluationModule_smul, additiveFunctorEvaluationModule_smul]
          exact NatTrans.naturality_apply θ.hom (φ r).asHom x }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On `(TauCeti.additiveFunctorEvaluationFunctor φ).obj F`, scalar multiplication by `r : R` acts
as `F.obj.map (φ r).asHom`. -/
@[simp]
theorem additiveFunctorEvaluationFunctor_obj_smul {D : Type u} [Category.{v} D] [Preadditive D]
    {X : D} {R : Type u'} [Ring R] (φ : R →+* End X) (F : D ⥤+ AddCommGrpCat.{w}) (r : R)
    (x : (additiveFunctorEvaluationFunctor.{w} φ).obj F) :
    r • x = (F.obj.map (φ r).asHom).hom x :=
  additiveFunctorEvaluationModule_smul φ F r x

/-- A natural transformation `θ : F ⟶ G` acts under `TauCeti.additiveFunctorEvaluationFunctor φ`
by its component `(θ.hom.app X).hom`. -/
@[simp]
theorem additiveFunctorEvaluationFunctor_map_hom_apply {D : Type u} [Category.{v} D]
    [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X)
    {F G : D ⥤+ AddCommGrpCat.{w}} (θ : F ⟶ G)
    (x : (additiveFunctorEvaluationFunctor.{w} φ).obj F) :
    ((additiveFunctorEvaluationFunctor.{w} φ).map θ).hom x = (θ.hom.app X).hom x :=
  (rfl)

/-- Forgetting the `R`-module structure on `TauCeti.additiveFunctorEvaluationFunctor φ` recovers
evaluation of the underlying functor at `X`. -/
@[expose]
noncomputable def additiveFunctorEvaluationFunctorCompForgetIso {D : Type u} [Category.{v} D]
    [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X) :
    additiveFunctorEvaluationFunctor.{w} φ ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅
      AdditiveFunctor.forget D AddCommGrpCat.{w} ⋙ (evaluation D AddCommGrpCat.{w}).obj X :=
  NatIso.ofComponents (fun _ ↦ AddEquiv.toAddCommGrpIso (AddEquiv.refl _))
    fun _ ↦ AddCommGrpCat.ext fun _ ↦ rfl

/-- The forgetful comparison `TauCeti.additiveFunctorEvaluationFunctorCompForgetIso` leaves
elements unchanged. -/
@[simp]
theorem additiveFunctorEvaluationFunctorCompForgetIso_hom_app_apply {D : Type u} [Category.{v} D]
    [Preadditive D] {X : D} {R : Type u'} [Ring R] (φ : R →+* End X)
    (F : D ⥤+ AddCommGrpCat.{w}) (x : (additiveFunctorEvaluationFunctor.{w} φ).obj F) :
    dsimp% (additiveFunctorEvaluationFunctorCompForgetIso.{w} φ).hom.app F x = x :=
  rfl

end TauCeti
