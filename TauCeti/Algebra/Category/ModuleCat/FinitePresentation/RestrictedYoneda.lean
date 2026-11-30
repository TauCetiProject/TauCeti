/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AdditiveFunctorEvaluation
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
public import TauCeti.Algebra.Category.ModuleCat.End
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Basic
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.RestrictedYoneda
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Algebra.Module.LinearMap.Defs

/-!
# Finitely presented modules as finitely presented functors

Because a module is finitely presented exactly when it is the cokernel of a morphism between
finitely generated projective modules (`TauCeti.presented_finiteProjectiveModules`), the Yoneda
description of finitely presented functors on a category of projective objects identifies the
finitely presented `R`-modules with `mod (proj R)`, the finitely presented functors on the category
of finitely generated projective `R`-modules. Evaluating a functor `F` in `mod (proj R)` at the
regular module `R` with the `R`-action induced by right multiplication on `R`
(`TauCeti.additiveFunctorEvaluationFunctor`) gives the inverse equivalence.

## Main definitions

* `TauCeti.finitePresentationEquivalenceMod`: the equivalence between the finitely presented
  `R`-modules and `mod (proj R)`.
* `TauCeti.finitePresentationEquivalenceModCompιIso`: the forward functor is `M ↦ (-, M)|_{proj R}`.
* `TauCeti.finitePresentationEquivalenceModCompEvaluationIso`: the composite of this equivalence
  with evaluation at `R` is the underlying abelian group of a module.
* `TauCeti.finitePresentationEvaluationFunctor`: evaluation at the regular module `R`, equipped
  with the `R`-action induced by right multiplication on `R`.
* `TauCeti.finitePresentationEvaluationFunctorCompForgetIso`: the underlying abelian group of
  `TauCeti.finitePresentationEvaluationFunctor` is evaluation at `R`.
* `TauCeti.finitePresentationEquivalenceModCompEvaluationFunctorIso`: composing
  `TauCeti.finitePresentationEquivalenceMod` with `TauCeti.finitePresentationEvaluationFunctor`
  recovers the identity functor on finitely presented `R`-modules.
* `TauCeti.finitePresentationEvaluationFunctorIso`: `TauCeti.finitePresentationEvaluationFunctor`
  is naturally isomorphic to `(TauCeti.finitePresentationEquivalenceMod R).inverse`.

## References

* M. Auslander, *Coherent functors*, Proceedings of the Conference on Categorical Algebra
  (La Jolla, 1965), Springer (1966), 189–231.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti

variable (R : Type u) [Ring R]

/-- **The finitely presented modules are `mod (proj R)`.** The functor `M ↦ (-, M)|_{proj R}` is an
equivalence from the finitely presented `R`-modules to the finitely presented functors on the
finitely generated projective `R`-modules. -/
noncomputable def finitePresentationEquivalenceMod :
    (finitePresentationModules R).FullSubcategory ≌
      (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory :=
  ObjectProperty.equivalenceMod (finiteProjectiveModules_le_categoryTheory_isProjective R)
    (presented_finiteProjectiveModules R).symm

/-- The functor of `finitePresentationEquivalenceMod` is `M ↦ (-, M)|_{proj R}`. -/
noncomputable def finitePresentationEquivalenceModCompιIso :
    (finitePresentationEquivalenceMod R).functor ⋙ (isFinitelyPresentedFunctor _).ι ≅
      (finitePresentationModules R).ι ⋙ (finiteProjectiveModules R).restrictedPreadditiveYoneda :=
  ObjectProperty.equivalenceModCompιIso _ _

noncomputable instance : (finitePresentationEquivalenceMod R).functor.Additive :=
  have : ((finitePresentationEquivalenceMod R).functor ⋙
      (isFinitelyPresentedFunctor _).ι).Additive :=
    Functor.additive_of_iso (finitePresentationEquivalenceModCompιIso R).symm
  Functor.additive_of_comp_faithful
    (finitePresentationEquivalenceMod R).functor (isFinitelyPresentedFunctor _).ι

private noncomputable def finitePresentationEvalComp
    (M : (finitePresentationModules R).FullSubcategory) :
    ((finitePresentationModules R).ι ⋙
        (finiteProjectiveModules R).restrictedPreadditiveYoneda ⋙
        (evaluation _ _).obj (op (finiteProjectiveModulesRegular R))).obj M ≅
      ((finitePresentationModules R).ι ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M :=
  (ModuleCat.homSelfLinearEquiv ℕ M.obj).toAddEquiv.toAddCommGrpIso

/-- The functor attached to a finitely presented `R`-module `M` takes the value `(R, M)` at the
regular module, and `(R, M)` is the underlying abelian group of `M`, naturally in `M`. -/
noncomputable def finitePresentationEquivalenceModCompEvaluationIso :
    ((finitePresentationEquivalenceMod R).functor ⋙ (isFinitelyPresentedFunctor _).ι) ⋙
        (evaluation _ _).obj (op (finiteProjectiveModulesRegular R)) ≅
      (finitePresentationModules R).ι ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  Functor.isoWhiskerRight (finitePresentationEquivalenceModCompιIso R) _ ≪≫
    NatIso.ofComponents (finitePresentationEvalComp R) fun {M N} f ↦
      AddCommGrpCat.ext fun g ↦ by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        dsimp [finitePresentationEvalComp, AddEquiv.toAddCommGrpIso]
        exact (ModuleCat.homSelfLinearEquiv_apply _).trans <|
          (congrArg (fun k : (finiteProjectiveModulesRegular R).obj ⟶ N.obj ↦ k.hom (1 : R))
            ((finiteProjectiveModules R).restrictedPreadditiveYoneda_map_app_apply f.hom
              (op (finiteProjectiveModulesRegular R)) g)).trans <|
          (ModuleCat.comp_apply (g : (finiteProjectiveModulesRegular R).obj ⟶ M.obj)
            f.hom (1 : R)).trans <|
          congrArg f.hom.hom (ModuleCat.homSelfLinearEquiv_apply _).symm

/-- The forward comparison `TauCeti.finitePresentationEquivalenceModCompEvaluationIso` evaluates
the Yoneda-represented morphism at `1 : R` after applying
`TauCeti.finitePresentationEquivalenceModCompιIso`. -/
@[simp]
theorem finitePresentationEquivalenceModCompEvaluationIso_hom_app_apply
    (M : (finitePresentationModules R).FullSubcategory)
    (x : ((finitePresentationEquivalenceMod R).functor.obj M).obj.obj
      (op (finiteProjectiveModulesRegular R))) :
    dsimp% (finitePresentationEquivalenceModCompEvaluationIso R).hom.app M x =
      (((finitePresentationEquivalenceModCompιIso R).hom.app M).app
        (op (finiteProjectiveModulesRegular R)) x :
          (finiteProjectiveModulesRegular R).obj ⟶ M.obj).hom (1 : R) := by
  dsimp [finitePresentationEquivalenceModCompEvaluationIso, finitePresentationEvalComp]
  exact ModuleCat.homSelfLinearEquiv_apply _

private theorem mulRight_comp_apply_one {M : ModuleCat.{u} R}
    (ψ : (finiteProjectiveModulesRegular R).obj ⟶ M) (r : R) :
    ((ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
        finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).hom ≫ ψ).hom
      (1 : R) = r • ψ.hom (1 : R) := by
  dsimp only [finiteProjectiveModulesRegular] at ψ ⊢
  rw [ModuleCat.hom_comp, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom]
  exact LinearMap.comp_mulRight_apply_one ψ.hom r

private noncomputable abbrev finitePresentationEvalModule :
    (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory ⥤
      ModuleCat.{u} R :=
  ModCat.ofFinitelyPresented _ ⋙
    additiveFunctorEvaluationFunctor
      ((finiteProjectiveModules R).regularMulRightEndRingEquiv
        (R₀ := finiteProjectiveModulesRegular R)
        (finiteProjectiveModulesRegularLinearEquiv R)).toRingHom

private noncomputable def finitePresentationEvalModuleCompForgetIso :
    finitePresentationEvalModule R ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      (isFinitelyPresentedFunctor _).ι ⋙
        (evaluation _ _).obj (op (finiteProjectiveModulesRegular R)) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ModCat.ofFinitelyPresented _)
      (additiveFunctorEvaluationFunctorCompForgetIso _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (ObjectProperty.ιOfLECompιIso (isFinitelyPresentedFunctor_le_additiveFunctor _)) _

private theorem finitePresentationEvalModuleCompForgetIso_hom_app_smul
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory)
    (r : R) (x : (finitePresentationEvalModule R).obj F) :
    (finitePresentationEvalModuleCompForgetIso R).hom.app F (r • x) =
      (F.obj.map (ObjectProperty.homMk
        (ModuleCat.ofHom (LinearMap.mulRight R r)) :
          finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op).hom
        ((finitePresentationEvalModuleCompForgetIso R).hom.app F x) := by
  have hcomp :
      (finitePresentationEvalModuleCompForgetIso R).hom.app F =
        (additiveFunctorEvaluationFunctorCompForgetIso _).hom.app
          ((ModCat.ofFinitelyPresented _).obj F) := by
    simp only [finitePresentationEvalModuleCompForgetIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, ObjectProperty.ιOfLECompιIso_hom_app, evaluation_obj_map,
      NatTrans.id_app, Category.id_comp]
    -- `((ModCat.ofFinitelyPresented _).obj F).obj` appears only in the implicit codomain type
    -- of `.hom.app ((ModCat.ofFinitelyPresented _).obj F)`, so `ObjectProperty.ιOfLE_obj_obj`
    -- cannot rewrite it in the term and `Category.comp_id` inside `simp only` does not unfold
    -- `@[implicit_reducible]` `ObjectProperty.ιOfLE`.
    exact Category.comp_id _
  have hmor :
      ((finiteProjectiveModules R).regularMulRightEndRingEquiv
        (R₀ := finiteProjectiveModulesRegular R)
        (finiteProjectiveModulesRegularLinearEquiv R) r).asHom =
        (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
          finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op := by
    rw [ObjectProperty.regularMulRightEndRingEquiv_apply_asHom]
    have hlin :
        (finiteProjectiveModulesRegularLinearEquiv R).symm.toLinearMap ∘ₗ
            LinearMap.mulRight R r ∘ₗ
            (finiteProjectiveModulesRegularLinearEquiv R).toLinearMap =
          LinearMap.mulRight R r := by
      refine LinearMap.ext fun y ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        finiteProjectiveModulesRegularLinearEquiv_apply,
        finiteProjectiveModulesRegularLinearEquiv_symm_apply]
      -- `↑(finiteProjectiveModulesRegular R).obj` is definitionally `R`, so the two
      -- `@LinearMap.mulRight` applications (on `R` and on the regular object)
      -- coincide definitionally.
      rfl
    exact congrArg (fun f : (finiteProjectiveModulesRegular R).obj →ₗ[R]
        (finiteProjectiveModulesRegular R).obj ↦
      (ObjectProperty.homMk (ModuleCat.ofHom f) :
        finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op) hlin
  rw [hcomp, additiveFunctorEvaluationFunctorCompForgetIso_hom_app_smul]
  dsimp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact congrArg (fun k ↦ (F.obj.map k).hom _) hmor

private theorem finitePresentationEvalComp_map_smul
    (M : (finitePresentationModules R).FullSubcategory) (r : R)
    (x : ((finitePresentationEquivalenceMod R).functor.obj M).obj.obj
      (op (finiteProjectiveModulesRegular R))) :
    (finitePresentationEquivalenceModCompEvaluationIso R).hom.app M
        (((finitePresentationEquivalenceMod R).functor.obj M).obj.map
          (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
            finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op x) =
      let y : M.obj := (finitePresentationEquivalenceModCompEvaluationIso R).hom.app M x
      (r • y : M.obj) := by
  rw [finitePresentationEquivalenceModCompEvaluationIso_hom_app_apply,
    finitePresentationEquivalenceModCompEvaluationIso_hom_app_apply]
  have hn := congrArg (fun k : (finiteProjectiveModulesRegular R).obj ⟶ M.obj ↦ k.hom (1 : R))
    (((finitePresentationEquivalenceModCompιIso R).hom.app M).naturality_apply
      (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
        finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op x)
  have hy :
      ((finiteProjectiveModules R).restrictedPreadditiveYoneda.obj M.obj).map
          (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
            finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op
          (((finitePresentationEquivalenceModCompιIso R).hom.app M).app
            (op (finiteProjectiveModulesRegular R)) x) =
        (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
          finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).hom ≫
          ((finitePresentationEquivalenceModCompιIso R).hom.app M).app
            (op (finiteProjectiveModulesRegular R)) x :=
    ObjectProperty.restrictedPreadditiveYoneda_obj_map_apply _ _ _ _
  have hy1 := congrArg (fun k : (finiteProjectiveModulesRegular R).obj ⟶ M.obj ↦ k.hom (1 : R)) hy
  exact hn.trans (hy1.trans (mulRight_comp_apply_one R _ r))

private noncomputable def finitePresentationEquivalenceModCompEvalForgetIso :
    ((finitePresentationEquivalenceMod R).functor ⋙ finitePresentationEvalModule R) ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      (finitePresentationModules R).ι ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (finitePresentationEvalModuleCompForgetIso R) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    finitePresentationEquivalenceModCompEvaluationIso R

private theorem finitePresentationEquivalenceModCompEvalForgetIso_hom_app_apply
    (M : (finitePresentationModules R).FullSubcategory)
    (x : (finitePresentationEvalModule R).obj
      ((finitePresentationEquivalenceMod R).functor.obj M)) :
    (finitePresentationEquivalenceModCompEvalForgetIso R).hom.app M x =
      (finitePresentationEquivalenceModCompEvaluationIso R).hom.app M
        ((finitePresentationEvalModuleCompForgetIso R).hom.app
          ((finitePresentationEquivalenceMod R).functor.obj M) x) := by
  simp only [finitePresentationEquivalenceModCompEvalForgetIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp,
    ConcreteCategory.comp_apply]

private noncomputable def finitePresentationEquivalenceModCompEvalModuleIso :
    (finitePresentationEquivalenceMod R).functor ⋙ finitePresentationEvalModule R ≅
      (finitePresentationModules R).ι :=
  NatIso.ofComponents
    (fun M ↦ ModuleCat.isoMk ((finitePresentationEquivalenceModCompEvalForgetIso R).app M)
      fun r ↦ AddCommGrpCat.ext fun x ↦ by
        have hsmul (A : ModuleCat.{u} R) (y : A) : (A.smul r).asHom y = r • y :=
          -- Mathlib's `ModuleCat.smul` is defined via `AddCommGrpCat.ofHom (fun m ↦ r • m)` with
          -- no `@[simp]` or apply lemma for `(A.smul r).asHom y`.
          rfl
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hsmul, hsmul,
          Iso.app_hom, finitePresentationEquivalenceModCompEvalForgetIso_hom_app_apply,
          finitePresentationEquivalenceModCompEvalForgetIso_hom_app_apply,
          finitePresentationEvalModuleCompForgetIso_hom_app_smul,
          finitePresentationEvalComp_map_smul])
    fun {M N} f ↦ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map_injective <| by
      simpa only [Functor.comp_map, Functor.map_comp, ModuleCat.isoMk_hom,
        ModuleCat.forget₂_map_homMk, Iso.app_hom] using
        (finitePresentationEquivalenceModCompEvalForgetIso R).hom.naturality f

private theorem finitePresentationEvalModule_mem
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory) :
    finitePresentationModules R ((finitePresentationEvalModule R).obj F) := by
  let E := finitePresentationEquivalenceMod R
  let e : (finitePresentationEvalModule R).obj F ≅ (E.inverse.obj F).obj :=
    (finitePresentationEvalModule R).mapIso (E.counitIso.app F).symm ≪≫
      (finitePresentationEquivalenceModCompEvalModuleIso R).app (E.inverse.obj F)
  exact (finitePresentationModules R).prop_of_iso e.symm (E.inverse.obj F).property

/-- Evaluation at the regular module `R`, equipped with the `R`-action induced by right
multiplication on `R`, as a functor from `mod (proj R)` to finitely presented `R`-modules. -/
noncomputable def finitePresentationEvaluationFunctor :
    (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory ⥤
      (finitePresentationModules R).FullSubcategory :=
  ObjectProperty.lift (finitePresentationModules R) (finitePresentationEvalModule R)
    (finitePresentationEvalModule_mem R)

private noncomputable def finitePresentationEvaluationFunctorCompιIso :
    finitePresentationEvaluationFunctor R ⋙ (finitePresentationModules R).ι ≅
      finitePresentationEvalModule R :=
  ObjectProperty.liftCompιIso (finitePresentationModules R)
    (finitePresentationEvalModule R) (finitePresentationEvalModule_mem R)

noncomputable instance : (finitePresentationEvaluationFunctor R).Additive :=
  have : (finitePresentationEvaluationFunctor R ⋙
      (finitePresentationModules R).ι).Additive :=
    Functor.additive_of_iso (finitePresentationEvaluationFunctorCompιIso R).symm
  Functor.additive_of_comp_faithful
    (finitePresentationEvaluationFunctor R) (finitePresentationModules R).ι

/-- The underlying abelian group of `(TauCeti.finitePresentationEvaluationFunctor R).obj F` is
`F` evaluated at the regular module `R`. -/
noncomputable def finitePresentationEvaluationFunctorCompForgetIso :
    (finitePresentationEvaluationFunctor R ⋙ (finitePresentationModules R).ι) ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      (isFinitelyPresentedFunctor _).ι ⋙
        (evaluation _ _).obj (op (finiteProjectiveModulesRegular R)) :=
  Functor.isoWhiskerRight (finitePresentationEvaluationFunctorCompιIso R)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ≪≫
    finitePresentationEvalModuleCompForgetIso R

private theorem finitePresentationEvaluationFunctorCompForgetIso_hom_app
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory)
    (x : ((finitePresentationEvaluationFunctor R).obj F).obj) :
    (finitePresentationEvaluationFunctorCompForgetIso R).hom.app F x =
      (finitePresentationEvalModuleCompForgetIso R).hom.app F
        (((finitePresentationEvaluationFunctorCompιIso R).hom.app F).hom x) := by
  simp only [finitePresentationEvaluationFunctorCompForgetIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
    ModuleCat.forget₂_map, AddCommGrpCat.hom_ofHom]
  -- `AddCommGrpCat.ofHom f.hom` uses the `AddMonoidHom` coercion of a `LinearMap`, whose
  -- underlying function is `f.hom` definitionally.
  rfl

/-- Under `TauCeti.finitePresentationEvaluationFunctorCompForgetIso`, scalar multiplication by
`r : R` corresponds to the action of right multiplication by `r` on the regular module `R`. -/
@[simp]
theorem finitePresentationEvaluationFunctorCompForgetIso_hom_app_smul
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory)
    (r : R) (x : ((finitePresentationEvaluationFunctor R).obj F).obj) :
    dsimp% (finitePresentationEvaluationFunctorCompForgetIso R).hom.app F (r • x) =
      (F.obj.map (ObjectProperty.homMk
        (ModuleCat.ofHom (LinearMap.mulRight R r)) :
          finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op).hom
        ((finitePresentationEvaluationFunctorCompForgetIso R).hom.app F x) := by
  rw [finitePresentationEvaluationFunctorCompForgetIso_hom_app,
    finitePresentationEvaluationFunctorCompForgetIso_hom_app,
    map_smul, finitePresentationEvalModuleCompForgetIso_hom_app_smul]

/-- Under `TauCeti.finitePresentationEvaluationFunctorCompForgetIso`, a natural transformation
`θ : F ⟶ G` acts by its component at `op (TauCeti.finiteProjectiveModulesRegular R)`. -/
@[simp]
theorem finitePresentationEvaluationFunctorCompForgetIso_hom_app_map
    {F G : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory}
    (θ : F ⟶ G) (x : ((finitePresentationEvaluationFunctor R).obj F).obj) :
    dsimp% (finitePresentationEvaluationFunctorCompForgetIso R).hom.app G
        (((finitePresentationEvaluationFunctor R).map θ).hom.hom x) =
      (θ.hom.app (op (finiteProjectiveModulesRegular R))).hom
        ((finitePresentationEvaluationFunctorCompForgetIso R).hom.app F x) :=
  NatTrans.naturality_apply (finitePresentationEvaluationFunctorCompForgetIso R).hom θ x

/-- Applying `TauCeti.finitePresentationEvaluationFunctor R` after
`TauCeti.finitePresentationEquivalenceMod R` recovers the identity functor on finitely presented
`R`-modules. -/
noncomputable def finitePresentationEquivalenceModCompEvaluationFunctorIso :
    (finitePresentationEquivalenceMod R).functor ⋙ finitePresentationEvaluationFunctor R ≅
      𝟭 (finitePresentationModules R).FullSubcategory :=
  Functor.fullyFaithfulCancelRight (finitePresentationModules R).ι <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (finitePresentationEvaluationFunctorCompιIso R) ≪≫
      finitePresentationEquivalenceModCompEvalModuleIso R ≪≫
      (Functor.leftUnitor _).symm

/-- The comparison `TauCeti.finitePresentationEquivalenceModCompEvaluationFunctorIso` evaluates a
Yoneda-represented morphism at `1 : R`. -/
@[simp]
theorem finitePresentationEquivalenceModCompEvaluationFunctorIso_hom_app_apply
    (M : (finitePresentationModules R).FullSubcategory)
    (x : ((finitePresentationEvaluationFunctor R).obj
      ((finitePresentationEquivalenceMod R).functor.obj M)).obj) :
    dsimp% ((finitePresentationEquivalenceModCompEvaluationFunctorIso R).hom.app M).hom x =
      (((finitePresentationEquivalenceModCompιIso R).hom.app M).app
        (op (finiteProjectiveModulesRegular R))
        ((finitePresentationEvaluationFunctorCompForgetIso R).hom.app _ x) :
          (finiteProjectiveModulesRegular R).obj ⟶ M.obj).hom (1 : R) := by
  let ι := (finitePresentationEvaluationFunctorCompιIso R).hom.app
    ((finitePresentationEquivalenceMod R).functor.obj M)
  have hcomp :
      ((finitePresentationEquivalenceModCompEvaluationFunctorIso R).hom.app M).hom =
        ι ≫ (finitePresentationEquivalenceModCompEvalModuleIso R).hom.app M := by
    rw [← ObjectProperty.ι_map, finitePresentationEquivalenceModCompEvaluationFunctorIso,
      Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.leftUnitor_inv_app,
      Category.comp_id, Category.id_comp, ι]
  have hx :
      ((finitePresentationEquivalenceModCompEvaluationFunctorIso R).hom.app M).hom x =
        ((finitePresentationEquivalenceModCompEvalModuleIso R).hom.app M).hom (ι.hom x) := by
    rw [hcomp, ModuleCat.comp_apply]
  have hmod :
      ((finitePresentationEquivalenceModCompEvalModuleIso R).hom.app M).hom (ι.hom x) =
        (finitePresentationEquivalenceModCompEvalForgetIso R).hom.app M (ι.hom x) := by
    simp only [finitePresentationEquivalenceModCompEvalModuleIso, NatIso.ofComponents_hom_app,
      ModuleCat.isoMk_hom, Iso.app_hom, ModuleCat.homMk_hom_apply]
  rw [hx, hmod, finitePresentationEvaluationFunctorCompForgetIso_hom_app,
    finitePresentationEquivalenceModCompEvalForgetIso_hom_app_apply]
  exact finitePresentationEquivalenceModCompEvaluationIso_hom_app_apply R M _

/-- Evaluation at the regular module `R`, equipped with its induced `R`-action, is naturally
isomorphic to `(TauCeti.finitePresentationEquivalenceMod R).inverse`. -/
noncomputable def finitePresentationEvaluationFunctorIso :
    finitePresentationEvaluationFunctor R ≅ (finitePresentationEquivalenceMod R).inverse :=
  CategoryTheory.Iso.isoInverseComp
    (finitePresentationEquivalenceModCompEvaluationFunctorIso R) ≪≫ Functor.rightUnitor _

/-- The component of `TauCeti.finitePresentationEvaluationFunctorIso R` at `F` is given by the
counit of `TauCeti.finitePresentationEquivalenceMod R` and
`TauCeti.finitePresentationEquivalenceModCompEvaluationFunctorIso R`. -/
@[simp]
theorem finitePresentationEvaluationFunctorIso_hom_app
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory) :
    (finitePresentationEvaluationFunctorIso R).hom.app F =
      (finitePresentationEvaluationFunctor R).map
          ((finitePresentationEquivalenceMod R).counitInv.app F) ≫
        (finitePresentationEquivalenceModCompEvaluationFunctorIso R).hom.app
          ((finitePresentationEquivalenceMod R).inverse.obj F) := by
  simp only [finitePresentationEvaluationFunctorIso, Iso.trans_hom, NatTrans.comp_app,
    Iso.isoInverseComp_hom_app, Functor.rightUnitor_hom_app]
  -- The codomain of `finitePresentationEquivalenceModCompEvaluationFunctorIso.hom.app` is
  -- `(𝟭 _).obj _`, which is definitionally equal to `_` (`Functor.id_obj`).
  exact Category.comp_id _

/-- The inverse component of `TauCeti.finitePresentationEvaluationFunctorIso R` at `F` is given by
`TauCeti.finitePresentationEquivalenceModCompEvaluationFunctorIso R` and the counit of
`TauCeti.finitePresentationEquivalenceMod R`. -/
@[simp]
theorem finitePresentationEvaluationFunctorIso_inv_app
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory) :
    (finitePresentationEvaluationFunctorIso R).inv.app F =
      (finitePresentationEquivalenceModCompEvaluationFunctorIso R).inv.app
          ((finitePresentationEquivalenceMod R).inverse.obj F) ≫
        (finitePresentationEvaluationFunctor R).map
          ((finitePresentationEquivalenceMod R).counit.app F) := by
  simp only [finitePresentationEvaluationFunctorIso, Iso.trans_inv, NatTrans.comp_app,
    Functor.rightUnitor_inv_app, Iso.isoInverseComp_inv_app, Category.id_comp]

/-- `TauCeti.finitePresentationEvaluationFunctor R` is an equivalence of categories. -/
noncomputable instance : (finitePresentationEvaluationFunctor R).IsEquivalence :=
  Functor.isEquivalence_of_iso (finitePresentationEvaluationFunctorIso R).symm

end TauCeti
