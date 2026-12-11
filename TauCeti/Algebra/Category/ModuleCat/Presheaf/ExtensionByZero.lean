/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Basic.Countable.Small
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Exact extension by zero for presheaves of modules

For a category `C`, an object `U : C`, presheaves of rings `R` on `C` and `S` on `Over U`, and an
isomorphism `φ : S ⟶ (Over.forget U).op ⋙ R`, we construct the left adjoint to
`PresheafOfModules.pushforward.{v} φ` whenever the hom-types `X ⟶ U` are `v`-small, sending a
presheaf of `S`-modules `F` to the presheaf whose sections over `V` are the coproduct
`∐_{h : V ⟶ U} F(V, h)`, with scalars on each summand restricted along the corresponding
component of `inv φ`. Smallness ensures that this coproduct exists in the chosen universe,
so we can index it directly by arrows into `U`.

Since coproducts in module categories are exact (`AB4`), this left adjoint
`PresheafOfModules.pullback φ` preserves finite limits; when the hom-types `X ⟶ U` are finite (in
particular, when `C` is a preorder or `U` is subterminal), finite coproducts coincide with finite
products and the pullback preserves all `v`-small limits.

## Main declarations

* `PresheafOfModules.isRightAdjoint_pushforward_over`: existence of the left adjoint to restriction
  to `Over U` in arbitrary module universes `v` for which `X ⟶ U` is `v`-small.
* `PresheafOfModules.preservesFiniteLimits_pullback_over`: left exactness of the pullback from
  `Over U`.
* `PresheafOfModules.preservesLimitsOfSize_pullback_over`: preservation of all `v`-small limits when
  each `X ⟶ U` is finite.

## References

* The Stacks Project, Modules on Sites, Section 18.19, Lemma 18.19.3 (tag 03DJ).
-/

public section

open CategoryTheory Limits Opposite

namespace PresheafOfModules

universe v v₁ u₁ w

noncomputable section

namespace ExtensionByZero

variable {C : Type u₁} [Category.{v₁} C] (U : C)

/-- The object of the opposite slice corresponding to a summand. -/
private abbrev overObj {V : C} (h : V ⟶ U) : (Over U)ᵒᵖ := op (Over.mk h)

/-- The morphism in the opposite slice induced by precomposition with `f.unop`. -/
private def overHom {V W : Cᵒᵖ} (f : V ⟶ W) (h : V.unop ⟶ U) :
    overObj U h ⟶ overObj U (f.unop ≫ h) :=
  (Over.homMk (U := Over.mk (f.unop ≫ h)) (V := Over.mk h) f.unop rfl).op

variable {U} {R : Cᵒᵖ ⥤ RingCat.{w}} {S : (Over U)ᵒᵖ ⥤ RingCat.{w}}
  (φ : S ⟶ (Over.forget U).op ⋙ R) [IsIso φ]

/-- The `h`-th summand of the extension of `F` at `V`, with scalars transported along `inv φ`. -/
private abbrev summand (F : PresheafOfModules.{v} S) {V : Cᵒᵖ} (h : V.unop ⟶ U) :
    ModuleCat.{v} (R.obj V) :=
  (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).obj (F.obj (overObj U h))

private lemma eqToHom_summand_apply (F : PresheafOfModules.{v} S) {V : Cᵒᵖ}
    {h₁ h₂ : V.unop ⟶ U} (e : h₁ = h₂) (x : summand φ F h₁) :
    (eqToHom (congrArg (summand φ F) e)).hom x =
      (F.map (eqToHom (congrArg (overObj U) e))).hom x := by
  subst e
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_coe, id_eq, F.map_id,
    ModuleCat.restrictScalarsId'_inv_app]
  rfl

/-- The component of the restriction map on the `h`-th summand. -/
private def summandMap (F : PresheafOfModules.{v} S) {V W : Cᵒᵖ} (f : V ⟶ W)
    (h : V.unop ⟶ U) :
    summand φ F h ⟶
      (ModuleCat.restrictScalars (R.map f).hom).obj (summand φ F (f.unop ≫ h)) :=
  (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).map (F.map (overHom U f h)) ≫
    (ModuleCat.restrictScalarsComp'App ((inv φ).app (overObj U h)).hom
      (S.map (overHom U f h)).hom _ rfl _).inv ≫
    (ModuleCat.restrictScalarsComp'App (R.map f).hom
      ((inv φ).app (overObj U (f.unop ≫ h))).hom _
      (congrArg RingCat.Hom.hom ((inv φ).naturality (overHom U f h)).symm) _).hom

private lemma summandMap_hom_apply (F : PresheafOfModules.{v} S) {V W : Cᵒᵖ} (f : V ⟶ W)
    (h : V.unop ⟶ U) (x : summand φ F h) :
    (summandMap φ F f h).hom x = (F.map (overHom U f h)).hom x :=
  rfl

private lemma summandMap_id (F : PresheafOfModules.{v} S) {V : Cᵒᵖ}
    (h : V.unop ⟶ U) :
    summandMap φ F (𝟙 V) h ≫
      (ModuleCat.restrictScalars (R.map (𝟙 V)).hom).map
        (eqToHom (congrArg (summand φ F) (Category.id_comp h))) =
      (ModuleCat.restrictScalarsId'App (R.map (𝟙 V)).hom
        (congrArg RingCat.Hom.hom (R.map_id V)) _).inv := by
  have heq : overHom U (𝟙 V) h ≫ eqToHom (congrArg (overObj U) (Category.id_comp h)) =
      𝟙 (overObj U h) := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    simp [overHom]
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
  exact (eqToHom_summand_apply φ F (Category.id_comp h) ((F.map (overHom U (𝟙 V) h)).hom x)).trans
    ((F.map_comp_apply _ _ x).symm.trans ((F.congr_map_apply heq x).trans (by
      simp only [F.map_id, ModuleCat.restrictScalarsId'_inv_app]
      rfl)))

private lemma summandMap_comp (F : PresheafOfModules.{v} S) {V W Z : Cᵒᵖ}
    (f : V ⟶ W) (g : W ⟶ Z) (h : V.unop ⟶ U) :
    summandMap φ F (f ≫ g) h ≫
      (ModuleCat.restrictScalars (R.map (f ≫ g)).hom).map
        (eqToHom (congrArg (summand φ F) (Category.assoc g.unop f.unop h))) =
      summandMap φ F f h ≫
        (ModuleCat.restrictScalars (R.map f).hom).map
          (summandMap φ F g (f.unop ≫ h)) ≫
        (ModuleCat.restrictScalarsComp'App (R.map f).hom (R.map g).hom (R.map (f ≫ g)).hom
          (congrArg RingCat.Hom.hom (R.map_comp f g)) _).inv := by
  have heq : overHom U (f ≫ g) h ≫ eqToHom (congrArg (overObj U) (Category.assoc g.unop f.unop h)) =
      overHom U f h ≫ overHom U g (f.unop ≫ h) := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    simp [overHom]
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
  exact (eqToHom_summand_apply φ F (Category.assoc g.unop f.unop h)
    ((F.map (overHom U (f ≫ g) h)).hom x)).trans
    ((F.map_comp_apply _ _ x).symm.trans ((F.congr_map_apply heq x).trans (F.map_comp_apply _ _ x)))

@[reassoc]
private lemma summandMap_naturality {F G : PresheafOfModules.{v} S} (α : F ⟶ G)
    {V W : Cᵒᵖ} (f : V ⟶ W) (h : V.unop ⟶ U) :
    summandMap φ F f h ≫
      (ModuleCat.restrictScalars (R.map f).hom).map
        ((ModuleCat.restrictScalars ((inv φ).app (overObj U (f.unop ≫ h))).hom).map
          (α.app (overObj U (f.unop ≫ h)))) =
      (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).map (α.app (overObj U h)) ≫
        summandMap φ G f h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
  exact PresheafOfModules.naturality_apply α (overHom U f h) x

/-- Transport an element to its summand and restrict the scalars back along `φ`. -/
private def restrictObjMap (F : PresheafOfModules.{v} S) (X : (Over U)ᵒᵖ) :
    F.obj X ⟶ (ModuleCat.restrictScalars (φ.app X).hom).obj
      (summand φ F (V := op X.unop.left) X.unop.hom) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    ((asIso φ).app X).ringCatIsoToRingEquiv).counitIso.inv.app (F.obj X)

private lemma restrictObjMap_hom_apply (F : PresheafOfModules.{v} S) (X : (Over U)ᵒᵖ)
    (x : F.obj X) : (restrictObjMap φ F X).hom x = x :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv_counitIso_inv_app_apply
    ((asIso φ).app X).ringCatIsoToRingEquiv (F.obj X) x

/-- Extend a map on the slice to a single summand by cancelling the scalar restrictions. -/
private def extendSummand {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (β : F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M) {V : Cᵒᵖ}
    (h : V.unop ⟶ U) :
    summand φ F h ⟶ M.obj V :=
  (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).map (β.app (overObj U h)) ≫
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      ((asIso φ).symm.app (overObj U h)).ringCatIsoToRingEquiv).counitIso.hom.app (M.obj V)

private lemma extendSummand_hom_apply {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (β : F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M) {V : Cᵒᵖ}
    (h : V.unop ⟶ U) (x : summand φ F h) :
    (extendSummand φ β h).hom x = (β.app (overObj U h)).hom x :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv_counitIso_hom_app_apply
    ((asIso φ).symm.app (overObj U h)).ringCatIsoToRingEquiv (M.obj V)
    ((β.app (overObj U h)).hom x)

/-- The functor giving the summand indexed by `h` at `V`. -/
private def summandFunctor (V : Cᵒᵖ) (h : V.unop ⟶ U) :
    PresheafOfModules.{v} S ⥤ ModuleCat.{v} (R.obj V) :=
  PresheafOfModules.evaluation S (overObj U h) ⋙
    ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom

/-- The discrete diagram of summands at `V : Cᵒᵖ`, as a functor from `PresheafOfModules.{v} S`. -/
private def diagramFunctor (V : Cᵒᵖ) :
    PresheafOfModules.{v} S ⥤ Discrete (V.unop ⟶ U) ⥤ ModuleCat.{v} (R.obj V) :=
  Functor.pi' (summandFunctor φ V) ⋙ (piEquivalenceFunctorDiscrete _ _).functor

private instance diagramFunctor_preservesLimitsOfSize (V : Cᵒᵖ) :
    PreservesLimitsOfSize.{v, v} (diagramFunctor.{v} φ V) :=
  preservesLimits_of_evaluation _ fun h ↦ by
    have e : diagramFunctor φ V ⋙ (CategoryTheory.evaluation _ _).obj h ≅
        summandFunctor φ V h.as :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (piEquivalenceFunctorDiscreteCompEvaluationIso _ h.as) ≪≫
        Functor.pi'CompEval (summandFunctor φ V) h.as
    have : PreservesLimitsOfSize.{v, v} (summandFunctor φ V h.as) := by
      unfold summandFunctor
      infer_instance
    exact preservesLimits_of_natIso e.symm

private instance diagramFunctor_preservesFiniteLimits (V : Cᵒᵖ) :
    PreservesFiniteLimits (diagramFunctor.{v} φ V) :=
  PreservesLimitsOfSize.preservesFiniteLimits.{v, v} _

section

variable [∀ X : C, Small.{v} (X ⟶ U)]

/-- The extension of a presheaf to `V : Cᵒᵖ`, as the coproduct over `V.unop ⟶ U`. -/
private abbrev obj (F : PresheafOfModules.{v} S) (V : Cᵒᵖ) : ModuleCat.{v} (R.obj V) :=
  ∐ summand φ F (V := V)

private def map (F : PresheafOfModules.{v} S) {V W : Cᵒᵖ} (f : V ⟶ W) :
    obj φ F V ⟶ (ModuleCat.restrictScalars (R.map f).hom).obj (obj φ F W) :=
  Limits.Sigma.desc fun h ↦
    summandMap φ F f h ≫
      (ModuleCat.restrictScalars (R.map f).hom).map (Limits.Sigma.ι (summand φ F) (f.unop ≫ h))

/-- Extension by zero of a presheaf of modules from `Over U` to `C`. -/
private def presheaf (F : PresheafOfModules.{v} S) : PresheafOfModules.{v} R where
  obj := obj φ F
  map := map φ F
  map_id V := Limits.Sigma.hom_ext _ _ fun h ↦ by
    have e : (𝟙 V).unop ≫ h = h := Category.id_comp h
    rw [map, Limits.Sigma.ι_comp_desc,
      ← Limits.Sigma.eqToHom_comp_ι (summand φ F) e.symm,
      (ModuleCat.restrictScalars _).map_comp, ← Category.assoc, summandMap_id,
      ← ModuleCat.restrictScalarsId'App_inv_naturality, ModuleCat.restrictScalarsId'_inv_app]
  map_comp {V W Z} f g := Limits.Sigma.hom_ext _ _ fun h ↦ by
    have e : (f ≫ g).unop ≫ h = g.unop ≫ f.unop ≫ h := unop_comp_assoc
    rw [map, Limits.Sigma.ι_comp_desc,
      ← Limits.Sigma.eqToHom_comp_ι (summand φ F) e.symm,
      (ModuleCat.restrictScalars _).map_comp, ← Category.assoc, summandMap_comp]
    simp only [map, Category.assoc, Limits.Sigma.ι_comp_desc_assoc, ← Functor.map_comp_assoc,
      Limits.Sigma.ι_comp_desc, ModuleCat.restrictScalarsComp'_inv_app]
    rw [← ModuleCat.restrictScalarsComp'App_inv_naturality]
    simp only [Functor.map_comp, Category.assoc]

@[simp]
private lemma presheaf_obj (F : PresheafOfModules.{v} S) (V : Cᵒᵖ) :
    (presheaf φ F).obj V = obj φ F V :=
  rfl

@[simp]
private lemma presheaf_map (F : PresheafOfModules.{v} S) {V W : Cᵒᵖ} (f : V ⟶ W) :
    (presheaf φ F).map f = map φ F f :=
  rfl

private def mapApp {F G : PresheafOfModules.{v} S} (α : F ⟶ G) (V : Cᵒᵖ) :
    obj φ F V ⟶ obj φ G V :=
  Limits.Sigma.map fun h ↦
    (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).map (α.app (overObj U h))

/-- Extension by zero as a functor `PresheafOfModules.{v} S ⥤ PresheafOfModules.{v} R`. -/
private def functor : PresheafOfModules.{v} S ⥤ PresheafOfModules.{v} R where
  obj := presheaf φ
  map α :=
    { app := mapApp φ α
      naturality {V W} f := Limits.Sigma.hom_ext _ _ fun h ↦ by
        simp only [presheaf_obj, presheaf_map, map, mapApp, Limits.Sigma.ι_comp_desc_assoc,
          ← Functor.map_comp, Limits.Sigma.ι_map, Category.assoc]
        rw [Functor.map_comp, reassoc_of% summandMap_naturality, Limits.Sigma.ι_map_assoc,
          Limits.Sigma.ι_comp_desc] }
  map_id F := PresheafOfModules.hom_ext fun V ↦ Limits.Sigma.hom_ext _ _ fun h ↦ by
    simp [mapApp]
  map_comp α β := PresheafOfModules.hom_ext fun V ↦ Limits.Sigma.hom_ext _ _ fun h ↦ by
    simp [mapApp]

@[simp]
private lemma functor_obj_obj (F : PresheafOfModules.{v} S) (V : Cᵒᵖ) :
    ((functor φ).obj F).obj V = obj φ F V :=
  rfl

@[simp]
private lemma functor_map_app {F G : PresheafOfModules.{v} S} (α : F ⟶ G) (V : Cᵒᵖ) :
    ((functor φ).map α).app V = mapApp φ α V :=
  rfl

private def restrictHom {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (α : presheaf φ F ⟶ M) :
    F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M where
  app X :=
    restrictObjMap φ F X ≫
      (ModuleCat.restrictScalars (φ.app X).hom).map
        (Limits.Sigma.ι (summand φ F (V := op X.unop.left)) X.unop.hom ≫
          α.app (op X.unop.left))
  naturality {X Y} f := by
    have hf : f.unop.left ≫ X.unop.hom = Y.unop.hom := Over.w f.unop
    have h1 : overHom U ((Over.forget U).op.map f) X.unop.hom ≫
        eqToHom (congrArg (overObj U) hf) = f := by
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      simp [overHom]
    have hdesc : Limits.Sigma.ι (summand φ F (V := op X.unop.left)) X.unop.hom ≫
        map φ F ((Over.forget U).op.map f) =
        summandMap φ F ((Over.forget U).op.map f) X.unop.hom ≫
          (ModuleCat.restrictScalars (R.map ((Over.forget U).op.map f)).hom).map
            (eqToHom (congrArg (summand φ F (V := op Y.unop.left)) hf)) ≫
          (ModuleCat.restrictScalars (R.map ((Over.forget U).op.map f)).hom).map
            (Limits.Sigma.ι (summand φ F (V := op Y.unop.left)) Y.unop.hom) := by
      rw [← (ModuleCat.restrictScalars _).map_comp,
        Limits.Sigma.eqToHom_comp_ι (summand φ F (V := op Y.unop.left)) hf.symm]
      exact Limits.Sigma.ι_comp_desc _ _
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : F.obj X) ↦ ?_)
    let y : summand φ F (V := op X.unop.left) X.unop.hom :=
      (restrictObjMap φ F X).hom x
    have hnat := PresheafOfModules.naturality_apply α ((Over.forget U).op.map f)
      ((Limits.Sigma.ι (summand φ F (V := op X.unop.left)) X.unop.hom).hom y)
    have hdesc_apply := congrArg (fun k ↦ k.hom y) hdesc
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, summandMap_hom_apply] at hdesc_apply
    have hmap : (map φ F ((Over.forget U).op.map f)).hom
        ((Limits.Sigma.ι (summand φ F (V := op X.unop.left)) X.unop.hom).hom y) =
        (Limits.Sigma.ι (summand φ F (V := op Y.unop.left)) Y.unop.hom).hom
          ((restrictObjMap φ F Y).hom ((F.map f).hom x)) := by
      have heq : (eqToHom (congrArg (summand φ F (V := op Y.unop.left)) hf)).hom
          ((F.map (overHom U ((Over.forget U).op.map f) X.unop.hom)).hom
            ((restrictObjMap φ F X).hom x)) =
          (restrictObjMap φ F Y).hom ((F.map f).hom x) := by
        simp only [restrictObjMap_hom_apply]
        exact (eqToHom_summand_apply φ F (V := op Y.unop.left) hf _).trans
          ((F.map_comp_apply _ _ x).symm.trans (F.congr_map_apply h1 x))
      exact hdesc_apply.trans
        (congrArg (Limits.Sigma.ι (summand φ F (V := op Y.unop.left)) Y.unop.hom).hom heq)
    exact (congrArg (α.app (op Y.unop.left)).hom hmap).symm.trans hnat

@[simp]
private lemma restrictHom_app {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (α : presheaf φ F ⟶ M) (X : (Over U)ᵒᵖ) :
    (restrictHom φ α).app X =
      restrictObjMap φ F X ≫
        (ModuleCat.restrictScalars (φ.app X).hom).map
          (Limits.Sigma.ι (summand φ F (V := op X.unop.left)) X.unop.hom ≫
            α.app (op X.unop.left)) :=
  rfl

private lemma restrictHom_app_apply {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (α : presheaf φ F ⟶ M) (X : (Over U)ᵒᵖ) (x : F.obj X) :
    ((restrictHom φ α).app X).hom x = (α.app (op X.unop.left)).hom
      ((Limits.Sigma.ι (summand φ F (V := op X.unop.left)) X.unop.hom).hom x) :=
  congrArg (Limits.Sigma.ι (summand φ F (V := op X.unop.left)) X.unop.hom ≫
    α.app (op X.unop.left)).hom (restrictObjMap_hom_apply φ F X x)

private def extendApp {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (β : F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M) (V : Cᵒᵖ) :
    obj φ F V ⟶ M.obj V :=
  Limits.Sigma.desc (extendSummand φ β)

private def extendHom {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (β : F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M) :
    presheaf φ F ⟶ M where
  app := extendApp φ β
  naturality {V W} f := Limits.Sigma.hom_ext _ _ fun h ↦ by
    simp only [presheaf_obj, presheaf_map, map, extendApp, Limits.Sigma.ι_comp_desc_assoc,
      Category.assoc, ← Functor.map_comp, Limits.Sigma.ι_comp_desc]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, summandMap_hom_apply]
    refine (extendSummand_hom_apply φ β (f.unop ≫ h)
      ((F.map (overHom U f h)).hom x)).trans ?_
    exact (PresheafOfModules.naturality_apply β (overHom U f h) x).trans
      (congrArg (M.map f).hom (extendSummand_hom_apply φ β h x).symm)

@[simp]
private lemma extendHom_app {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (β : F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M) (V : Cᵒᵖ) :
    (extendHom φ β).app V = extendApp φ β V :=
  rfl

/-- Hom-set equivalence between extension by zero and restriction to `Over U`. -/
private def homEquiv (F : PresheafOfModules.{v} S) (M : PresheafOfModules.{v} R) :
    ((functor φ).obj F ⟶ M) ≃ (F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M) where
  toFun := restrictHom φ
  invFun := extendHom φ
  left_inv α := PresheafOfModules.hom_ext fun V ↦ Limits.Sigma.hom_ext _ _ fun h ↦ by
    simp only [extendHom_app, extendApp, Limits.Sigma.ι_comp_desc]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
    exact (extendSummand_hom_apply φ (restrictHom φ α) h x).trans
      (restrictHom_app_apply φ α (overObj U h) x)
  right_inv β := PresheafOfModules.hom_ext fun X ↦ by
    simp only [restrictHom_app, extendHom_app, extendApp, Limits.Sigma.ι_comp_desc]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : F.obj X) ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, restrictObjMap_hom_apply]
    exact extendSummand_hom_apply φ β (V := op X.unop.left) X.unop.hom x

@[simp]
private lemma homEquiv_symm_apply_app {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (β : F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M) (V : Cᵒᵖ) :
    ((homEquiv φ F M).symm β).app V = extendApp φ β V :=
  rfl

/-- Extension by zero is left adjoint to restriction to `Over U`. -/
private def adjunction : functor.{v} φ ⊣ PresheafOfModules.pushforward.{v} φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv φ
      homEquiv_naturality_left_symm {F F' M} α β :=
        PresheafOfModules.hom_ext fun V ↦ Limits.Sigma.hom_ext _ _ fun h ↦ by
          simp only [comp_app, homEquiv_symm_apply_app, functor_map_app, extendApp, mapApp,
            Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_map_assoc, functor_obj_obj]
          refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
          exact (extendSummand_hom_apply φ (α ≫ β) h x).trans
            (extendSummand_hom_apply φ β h ((α.app (overObj U h)).hom x)).symm
      homEquiv_naturality_right {F M M'} α β := PresheafOfModules.hom_ext fun X ↦ by
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : F.obj X) ↦ ?_)
        refine (restrictHom_app_apply φ (α ≫ β) X x).trans ?_
        exact congrArg (β.app (op X.unop.left)).hom (restrictHom_app_apply φ α X x).symm }

/-- Evaluating extension by zero at `V` is taking the coproduct of `diagramFunctor φ V`. -/
private def evaluationIsoColim (V : Cᵒᵖ) :
    functor.{v} φ ⋙ PresheafOfModules.evaluation R V ≅ diagramFunctor φ V ⋙ colim :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    simp only [Iso.refl_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

private instance evaluation_preservesFiniteLimits (V : Cᵒᵖ) :
    PreservesFiniteLimits (functor.{v} φ ⋙ PresheafOfModules.evaluation R V) :=
  preservesFiniteLimits_of_natIso (evaluationIsoColim φ V).symm

private instance preservesFiniteLimits_functor : PreservesFiniteLimits (functor.{v} φ) where
  preservesFiniteLimits _J _ _ :=
    { preservesLimit {_K} :=
        { preserves hc := ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _
            fun V ↦ isLimitOfPreserves (functor.{v} φ ⋙ PresheafOfModules.evaluation R V) hc⟩ } }

end

private lemma preservesLimitsOfSize_functor [∀ X : C, Finite (X ⟶ U)] :
    PreservesLimitsOfSize.{v, v} (functor.{v} φ) where
  preservesLimitsOfShape {J} _ :=
    { preservesLimit {_K} :=
        { preserves hc := ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun V ↦ by
            have : HasFiniteBiproducts (ModuleCat.{v} (R.obj V)) :=
              Abelian.hasFiniteBiproducts
            have : PreservesLimitsOfShape J
                (colim (J := Discrete (V.unop ⟶ U))
                  (C := ModuleCat.{v} (R.obj V))) :=
              preservesLimitsOfShape_of_natIso
                (HasBiproductsOfShape.colimIsoLim (J := V.unop ⟶ U)
                  (C := ModuleCat.{v} (R.obj V))).symm
            have : PreservesLimitsOfShape J (functor.{v} φ ⋙ PresheafOfModules.evaluation R V) :=
              preservesLimitsOfShape_of_natIso (evaluationIsoColim.{v} φ V).symm
            exact isLimitOfPreserves (functor.{v} φ ⋙ PresheafOfModules.evaluation R V) hc⟩ } }

end ExtensionByZero

variable {C : Type u₁} [Category.{v₁} C] {U : C}
  {R : Cᵒᵖ ⥤ RingCat.{w}} {S : (Over U)ᵒᵖ ⥤ RingCat.{w}}
  (φ : S ⟶ (Over.forget U).op ⋙ R) [IsIso φ]

/-- Restriction of module presheaves to `Over U` along an isomorphism of presheaves of rings has a
left adjoint in every module universe `v` for which each hom-type `X ⟶ U` is `v`-small, given by
extension by zero. -/
instance isRightAdjoint_pushforward_over [∀ X : C, Small.{v} (X ⟶ U)] :
    (PresheafOfModules.pushforward.{v} φ).IsRightAdjoint :=
  (ExtensionByZero.adjunction.{v} φ).isRightAdjoint

/-- Extension by zero from `Over U` along an isomorphism of presheaves of rings preserves finite
limits. Together with its left adjoint structure, this makes extension by zero exact. -/
instance preservesFiniteLimits_pullback_over [∀ X : C, Small.{v} (X ⟶ U)] :
    PreservesFiniteLimits (PresheafOfModules.pullback.{v} φ) :=
  preservesFiniteLimits_of_natIso
    ((ExtensionByZero.adjunction.{v} φ).leftAdjointUniq
      (PresheafOfModules.pullbackPushforwardAdjunction.{v} φ))

/-- When each hom-type `X ⟶ U` is finite (for example in a preorder or for a subterminal `U`),
extension by zero from `Over U` preserves all `v`-small limits. -/
instance preservesLimitsOfSize_pullback_over [∀ X : C, Finite (X ⟶ U)] :
    PreservesLimitsOfSize.{v, v} (PresheafOfModules.pullback.{v} φ) := by
  have := ExtensionByZero.preservesLimitsOfSize_functor.{v} φ
  exact preservesLimits_of_natIso
    ((ExtensionByZero.adjunction.{v} φ).leftAdjointUniq
      (PresheafOfModules.pullbackPushforwardAdjunction.{v} φ))

end

end PresheafOfModules
