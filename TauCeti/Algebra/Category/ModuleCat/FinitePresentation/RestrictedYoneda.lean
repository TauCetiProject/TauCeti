/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AdditiveFunctorEvaluation
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Basic
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.RestrictedYoneda
public import TauCeti.CategoryTheory.Functor.RingEquivEnd
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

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

private def finitePresentationEvalComp (M : (finitePresentationModules R).FullSubcategory) :
    ((finitePresentationModules R).ι ⋙
        (finiteProjectiveModules R).restrictedPreadditiveYoneda ⋙
        (evaluation _ _).obj (op (finiteProjectiveModulesRegular R))).obj M ≅
      ((finitePresentationModules R).ι ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M :=
  (ModuleCat.homAddEquiv.trans
    (LinearMap.ringLmapEquivSelf R ℕ M.obj).toAddEquiv).toAddCommGrpIso

private theorem finitePresentationEvalComp_hom_apply
    (M : (finitePresentationModules R).FullSubcategory)
    (g : ((finiteProjectiveModules R).restrictedPreadditiveYoneda.obj M.obj).obj
      (op (finiteProjectiveModulesRegular R))) :
    (finitePresentationEvalComp R M).hom g =
      (g : (finiteProjectiveModulesRegular R).obj ⟶ M.obj).hom (1 : R) :=
  rfl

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
        dsimp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.ι_obj, ObjectProperty.ι_map,
          evaluation_obj_map]
        rw [finitePresentationEvalComp_hom_apply, finitePresentationEvalComp_hom_apply,
          (finiteProjectiveModules R).restrictedPreadditiveYoneda_map_app_apply f.hom
            (op (finiteProjectiveModulesRegular R)) g]
        exact ModuleCat.comp_apply (g : (finiteProjectiveModulesRegular R).obj ⟶ M.obj) f.hom _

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
  dsimp [finitePresentationEquivalenceModCompEvaluationIso]
  exact finitePresentationEvalComp_hom_apply R M _

private noncomputable def regularMulRightEndHom :
    R →+* End (op (finiteProjectiveModulesRegular R)) :=
  (endOpRingEquiv _).toRingHom.comp <|
    (RingHom.op (((finiteProjectiveModules R).fullyFaithfulι.ringEquivEnd
      (finiteProjectiveModulesRegular R)).symm.toRingHom.comp
        ((ModuleCat.endRingEquiv (ModuleCat.of R R)).symm.toRingHom.comp
          (RingEquiv.moduleEndSelf R).toRingHom))).comp
      (RingEquiv.opOp R).toRingHom

private theorem regularMulRightEndHom_asHom (r : R) :
    (regularMulRightEndHom R r).asHom =
      (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
        finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op := by
  refine congrArg Quiver.Hom.op (ObjectProperty.hom_ext _ ?_)
  let g : End ((finiteProjectiveModules R).ι.obj (finiteProjectiveModulesRegular R)) :=
    ((ModuleCat.endRingEquiv (ModuleCat.of R R)).symm
      (RingEquiv.moduleEndSelf R (MulOpposite.op r)))
  have hp :
      ((regularMulRightEndHom R r).asHom.unop).hom =
        (finiteProjectiveModules R).ι.map
          (((finiteProjectiveModules R).fullyFaithfulι.ringEquivEnd
            (finiteProjectiveModulesRegular R)).symm g).asHom :=
    congrArg (fun f : (finiteProjectiveModulesRegular R) ⟶ (finiteProjectiveModulesRegular R) ↦
        f.hom)
      (congrArg Quiver.Hom.unop
        (endOpRingEquiv_apply_asHom (finiteProjectiveModulesRegular R)
          (MulOpposite.op (((finiteProjectiveModules R).fullyFaithfulι.ringEquivEnd
            (finiteProjectiveModulesRegular R)).symm g))))
  have hq :
      (finiteProjectiveModules R).ι.map
          (((finiteProjectiveModules R).fullyFaithfulι.ringEquivEnd
            (finiteProjectiveModulesRegular R)).symm g).asHom = g.asHom :=
    (congrArg (finiteProjectiveModules R).ι.map
      ((finiteProjectiveModules R).fullyFaithfulι.ringEquivEnd_symm_apply_asHom
        (finiteProjectiveModulesRegular R) g)).trans
      ((finiteProjectiveModules R).fullyFaithfulι.map_preimage g.asHom)
  have hg : ModuleCat.Hom.hom g.asHom = RingEquiv.moduleEndSelf R (MulOpposite.op r) := by
    rw [← ModuleCat.endRingEquiv_apply]
    exact (ModuleCat.endRingEquiv (ModuleCat.of R R)).apply_symm_apply _
  have hmul : RingEquiv.moduleEndSelf R (MulOpposite.op r) = LinearMap.mulRight R r := by
    refine LinearMap.ext fun y ↦ ?_
    rw [RingEquiv.moduleEndSelf_apply, DistribSMul.toLinearMap_apply, op_smul_eq_mul,
      LinearMap.mulRight_apply]
  exact hp.trans (hq.trans (ModuleCat.hom_ext (hg.trans hmul)))

private theorem mulRight_comp_apply_one {M : ModuleCat.{u} R}
    (ψ : (finiteProjectiveModulesRegular R).obj ⟶ M) (r : R) :
    ((ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
        finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).hom ≫ ψ).hom
      (1 : R) = r • ψ.hom (1 : R) := by
  have hcomp :
      ((ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r)) :
          finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).hom ≫ ψ).hom =
        ψ.hom ∘ₗ LinearMap.mulRight R r :=
    ModuleCat.hom_comp _ _
  have h1 := LinearMap.congr_fun hcomp (1 : R)
  have hmul : (LinearMap.mulRight R r) (1 : R) = r • (1 : R) := by
    rw [LinearMap.mulRight_apply, one_mul, smul_eq_mul, mul_one]
  exact h1.trans <| (congrArg ψ.hom hmul).trans (map_smul ψ.hom r (1 : R))

private noncomputable def finitePresentationEvalModule :
    (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory ⥤
      ModuleCat.{u} R :=
  ModCat.ofFinitelyPresented _ ⋙ additiveFunctorEvaluationFunctor (regularMulRightEndHom R)

private theorem finitePresentationEvalModule_obj_smul
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory)
    (r : R) (x : (finitePresentationEvalModule R).obj F) :
    r • x = (F.obj.map (regularMulRightEndHom R r).asHom).hom x :=
  additiveFunctorEvaluationFunctor_obj_smul (regularMulRightEndHom R)
    ((ModCat.ofFinitelyPresented _).obj F) r x

private theorem finitePresentationEvalComp_map_smul
    (M : (finitePresentationModules R).FullSubcategory) (r : R)
    (x : ((finitePresentationEquivalenceMod R).functor.obj M).obj.obj
      (op (finiteProjectiveModulesRegular R))) :
    (finitePresentationEquivalenceModCompEvaluationIso R).hom.app M
        (((finitePresentationEquivalenceMod R).functor.obj M).obj.map
          (regularMulRightEndHom R r).asHom x) =
      let y : M.obj := (finitePresentationEquivalenceModCompEvaluationIso R).hom.app M x
      (r • y : M.obj) := by
  rw [finitePresentationEquivalenceModCompEvaluationIso_hom_app_apply,
    finitePresentationEquivalenceModCompEvaluationIso_hom_app_apply]
  have hn := congrArg (fun k : (finiteProjectiveModulesRegular R).obj ⟶ M.obj ↦ k.hom (1 : R))
    (((finitePresentationEquivalenceModCompιIso R).hom.app M).naturality_apply
      (regularMulRightEndHom R r).asHom x)
  rw [regularMulRightEndHom_asHom] at hn ⊢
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

private noncomputable def finitePresentationEvalCompLinearEquiv
    (M : (finitePresentationModules R).FullSubcategory) :
    (finitePresentationEvalModule R).obj ((finitePresentationEquivalenceMod R).functor.obj M) ≃ₗ[R]
      M.obj :=
  let φ :
      (finitePresentationEvalModule R).obj
          ((finitePresentationEquivalenceMod R).functor.obj M) →ₗ[R] M.obj :=
    { toFun := fun x ↦ (finitePresentationEquivalenceModCompEvaluationIso R).hom.app M x
      map_add' := fun x y ↦
        ((finitePresentationEquivalenceModCompEvaluationIso R).hom.app M).hom.map_add x y
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, finitePresentationEvalModule_obj_smul]
        exact finitePresentationEvalComp_map_smul R M r x }
  LinearEquiv.ofBijective φ
    (ConcreteCategory.bijective_of_isIso
      ((finitePresentationEquivalenceModCompEvaluationIso R).hom.app M))

private theorem finitePresentationEvalCompLinearEquiv_apply
    (M : (finitePresentationModules R).FullSubcategory)
    (x : (finitePresentationEvalModule R).obj
      ((finitePresentationEquivalenceMod R).functor.obj M)) :
    finitePresentationEvalCompLinearEquiv R M x =
      (finitePresentationEquivalenceModCompEvaluationIso R).hom.app M x :=
  rfl

private noncomputable def finitePresentationEquivalenceModCompEvalModuleIso :
    (finitePresentationEquivalenceMod R).functor ⋙ finitePresentationEvalModule R ≅
      (finitePresentationModules R).ι :=
  NatIso.ofComponents (fun M ↦ (finitePresentationEvalCompLinearEquiv R M).toModuleIso)
    fun {M N} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
      exact (finitePresentationEquivalenceModCompEvaluationIso R).hom.naturality_apply f x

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

/-- The underlying abelian group of `(TauCeti.finitePresentationEvaluationFunctor R).obj F` is
`F` evaluated at the regular module `R`. -/
noncomputable def finitePresentationEvaluationFunctorCompForgetIso :
    (finitePresentationEvaluationFunctor R ⋙ (finitePresentationModules R).ι) ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      (isFinitelyPresentedFunctor _).ι ⋙
        (evaluation _ _).obj (op (finiteProjectiveModulesRegular R)) :=
  NatIso.ofComponents
    (fun _ ↦ AddEquiv.toAddCommGrpIso (AddEquiv.refl _))
    fun _ ↦ AddCommGrpCat.ext fun _ ↦ rfl

private theorem finitePresentationEvaluationFunctorCompForgetIso_hom_app_apply
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory)
    (x : ((finitePresentationEvaluationFunctor R).obj F).obj) :
    (finitePresentationEvaluationFunctorCompForgetIso R).hom.app F x = x :=
  rfl

private theorem finitePresentationEvaluationFunctor_obj_smul
    (F : (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory)
    (r : R) (x : ((finitePresentationEvaluationFunctor R).obj F).obj) :
    r • x =
      (F.obj.map (ObjectProperty.homMk
        (ModuleCat.ofHom (LinearMap.mulRight R r)) :
          finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R).op).hom x := by
  rw [← regularMulRightEndHom_asHom]
  exact additiveFunctorEvaluationFunctor_obj_smul (regularMulRightEndHom R)
    ((ModCat.ofFinitelyPresented _).obj F) r x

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
  rw [finitePresentationEvaluationFunctorCompForgetIso_hom_app_apply,
    finitePresentationEvaluationFunctorCompForgetIso_hom_app_apply,
    finitePresentationEvaluationFunctor_obj_smul]

/-- Applying `TauCeti.finitePresentationEvaluationFunctor R` after
`TauCeti.finitePresentationEquivalenceMod R` recovers the identity functor on finitely presented
`R`-modules. -/
noncomputable def finitePresentationEquivalenceModCompEvaluationFunctorIso :
    (finitePresentationEquivalenceMod R).functor ⋙ finitePresentationEvaluationFunctor R ≅
      𝟭 (finitePresentationModules R).FullSubcategory :=
  Functor.fullyFaithfulCancelRight (finitePresentationModules R).ι <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ObjectProperty.liftCompιIso _ _ _) ≪≫
      finitePresentationEquivalenceModCompEvalModuleIso R ≪≫
      (Functor.leftUnitor _).symm

private theorem finitePresentationEquivalenceModCompEvaluationFunctorIso_hom_app_apply_aux
    (M : (finitePresentationModules R).FullSubcategory)
    (x : ((finitePresentationEvaluationFunctor R).obj
      ((finitePresentationEquivalenceMod R).functor.obj M)).obj) :
    dsimp% ((finitePresentationEquivalenceModCompEvaluationFunctorIso R).hom.app M).hom x =
      (((finitePresentationEquivalenceModCompιIso R).hom.app M).app
        (op (finiteProjectiveModulesRegular R))
        ((finitePresentationEvaluationFunctorCompForgetIso R).hom.app _ x) :
          (finiteProjectiveModulesRegular R).obj ⟶ M.obj).hom (1 : R) := by
  have hcomp :
      ((finitePresentationEquivalenceModCompEvaluationFunctorIso R).hom.app M).hom =
        (ObjectProperty.liftCompιIso (finitePresentationModules R)
            (finitePresentationEvalModule R) (finitePresentationEvalModule_mem R)).hom.app _ ≫
          (finitePresentationEquivalenceModCompEvalModuleIso R).hom.app M := by
    rw [← ObjectProperty.ι_map, finitePresentationEquivalenceModCompEvaluationFunctorIso,
      Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
    rfl
  have hx := ConcreteCategory.congr_hom hcomp x
  exact hx.trans (finitePresentationEquivalenceModCompEvaluationIso_hom_app_apply R M _)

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
          (finiteProjectiveModulesRegular R).obj ⟶ M.obj).hom (1 : R) :=
  finitePresentationEquivalenceModCompEvaluationFunctorIso_hom_app_apply_aux R M x

/-- Evaluation at the regular module `R`, equipped with its induced `R`-action, is naturally
isomorphic to `(TauCeti.finitePresentationEquivalenceMod R).inverse`. -/
noncomputable def finitePresentationEvaluationFunctorIso :
    finitePresentationEvaluationFunctor R ≅ (finitePresentationEquivalenceMod R).inverse :=
  CategoryTheory.Iso.isoInverseComp
    (finitePresentationEquivalenceModCompEvaluationFunctorIso R) ≪≫ Functor.rightUnitor _

end TauCeti
