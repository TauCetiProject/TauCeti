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

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Exact extension by zero for presheaves of modules

For a category `C`, an object `U : C`, presheaves of rings `R` on `C` and `S` on `Over U`, and an
isomorphism `φ : S ⟶ (Over.forget U).op ⋙ R`, we construct the left adjoint to
`PresheafOfModules.pushforward.{v} φ` whenever the hom-types `X ⟶ U` are `v`-small, sending a
presheaf of `S`-modules `F` to the presheaf whose sections over `V` are the coproduct
`∐_{h : V ⟶ U} F(V, h)`.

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

variable {C : Type u₁} [Category.{v₁} C] (U : C) [∀ X : C, Small.{v} (X ⟶ U)]

/-- The object of `(Over U)ᵒᵖ` corresponding to a `v`-shrunk morphism `V ⟶ U`. -/
private abbrev overObj {V : C} (h : Shrink.{v} (V ⟶ U)) : (Over U)ᵒᵖ :=
  op (Over.mk ((equivShrink (V ⟶ U)).symm h))

/-- The `v`-shrunk morphism `X.unop.left ⟶ U` associated to an object `X : (Over U)ᵒᵖ`. -/
private def shrinkHom (X : (Over U)ᵒᵖ) : Shrink.{v} (X.unop.left ⟶ U) :=
  equivShrink (X.unop.left ⟶ U) X.unop.hom

private lemma overObj_shrinkHom (X : (Over U)ᵒᵖ) : overObj U (shrinkHom U X) = X := by
  rcases X with ⟨⟨left, ⟨⟩, hom⟩⟩
  simp only [overObj, shrinkHom, unop_op, Equiv.symm_apply_apply]
  rfl

private lemma shrinkHom_overObj {V : C} (h : Shrink.{v} (V ⟶ U)) :
    shrinkHom U (overObj U h) = h := by
  simp [shrinkHom, overObj]

/-- Precomposing a shrunk morphism `V.unop ⟶ U` with `f.unop : W.unop ⟶ V.unop`. -/
private def compHom {V W : Cᵒᵖ} (f : V ⟶ W) (h : Shrink.{v} (V.unop ⟶ U)) :
    Shrink.{v} (W.unop ⟶ U) :=
  equivShrink (W.unop ⟶ U) (f.unop ≫ (equivShrink (V.unop ⟶ U)).symm h)

private lemma compHom_id {V : Cᵒᵖ} (h : Shrink.{v} (V.unop ⟶ U)) :
    compHom U (𝟙 V) h = h := by
  simp [compHom]

private lemma compHom_comp {V W Z : Cᵒᵖ} (f : V ⟶ W) (g : W ⟶ Z)
    (h : Shrink.{v} (V.unop ⟶ U)) :
    compHom U (f ≫ g) h = compHom U g (compHom U f h) := by
  simp [compHom, Category.assoc]

/-- The morphism in `(Over U)ᵒᵖ` over `f : V ⟶ W` connecting `h` to `compHom U f h`. -/
private def overHom {V W : Cᵒᵖ} (f : V ⟶ W) (h : Shrink.{v} (V.unop ⟶ U)) :
    overObj U h ⟶ overObj U (compHom U f h) :=
  (Over.homMk (U := Over.mk ((equivShrink _).symm (compHom U f h)))
    (V := Over.mk ((equivShrink _).symm h)) f.unop (by simp [compHom])).op

variable {U} {R : Cᵒᵖ ⥤ RingCat.{w}} {S : (Over U)ᵒᵖ ⥤ RingCat.{w}}
  (φ : S ⟶ (Over.forget U).op ⋙ R) [IsIso φ]

private lemma inv_app_comp_map {V W : Cᵒᵖ} (f : V ⟶ W) (h : Shrink.{v} (V.unop ⟶ U)) :
    (inv φ).app (overObj U h) ≫ S.map (overHom U f h) =
      R.map f ≫ (inv φ).app (overObj U (compHom U f h)) :=
  ((inv φ).naturality (overHom U f h)).symm

private lemma map_eqToHom_overObj_shrinkHom (X : (Over U)ᵒᵖ) :
    S.map (eqToHom (overObj_shrinkHom U X).symm) =
      φ.app X ≫ (inv φ).app (overObj U (shrinkHom U X)) := by
  have h1 := φ.naturality (eqToHom (overObj_shrinkHom U X).symm)
  have h2 : ((Over.forget U).op ⋙ R).map (eqToHom (overObj_shrinkHom U X).symm) =
      𝟙 (((Over.forget U).op ⋙ R).obj X) :=
    (eqToHom_map ((Over.forget U).op ⋙ R) (overObj_shrinkHom U X).symm).trans (eqToHom_refl _ _)
  rw [h2, Category.comp_id] at h1
  calc
    S.map (eqToHom (overObj_shrinkHom U X).symm)
      = S.map (eqToHom (overObj_shrinkHom U X).symm) ≫
          φ.app (overObj U (shrinkHom U X)) ≫ (inv φ).app (overObj U (shrinkHom U X)) := by
            simp
    _ = φ.app X ≫ (inv φ).app (overObj U (shrinkHom U X)) := by
          rw [← Category.assoc, h1]

/-- The `h`-th summand of the extension of `F` at `V`, with scalars transported along `inv φ`. -/
private abbrev summand (F : PresheafOfModules.{v} S) {V : Cᵒᵖ} (h : Shrink.{v} (V.unop ⟶ U)) :
    ModuleCat.{v} (R.obj V) :=
  (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).obj (F.obj (overObj U h))

private lemma eqToHom_summand_apply (F : PresheafOfModules.{v} S) {V : Cᵒᵖ}
    {h₁ h₂ : Shrink.{v} (V.unop ⟶ U)} (e : h₁ = h₂) (x : summand φ F h₁) :
    (eqToHom (congrArg (summand φ F) e)).hom x =
      (F.map (eqToHom (congrArg (overObj U) e))).hom x := by
  subst e
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_coe, id_eq, F.map_id,
    ModuleCat.restrictScalarsId'_inv_app]
  rfl

/-- The component of the restriction map on the `h`-th summand. -/
private def summandMap (F : PresheafOfModules.{v} S) {V W : Cᵒᵖ} (f : V ⟶ W)
    (h : Shrink.{v} (V.unop ⟶ U)) :
    summand φ F h ⟶
      (ModuleCat.restrictScalars (R.map f).hom).obj (summand φ F (compHom U f h)) :=
  (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).map (F.map (overHom U f h)) ≫
    (ModuleCat.restrictScalarsComp'App ((inv φ).app (overObj U h)).hom
      (S.map (overHom U f h)).hom _ rfl _).inv ≫
    (ModuleCat.restrictScalarsComp'App (R.map f).hom
      ((inv φ).app (overObj U (compHom U f h))).hom _
      (congrArg RingCat.Hom.hom (inv_app_comp_map φ f h)) _).hom

private lemma summandMap_hom_apply (F : PresheafOfModules.{v} S) {V W : Cᵒᵖ} (f : V ⟶ W)
    (h : Shrink.{v} (V.unop ⟶ U)) (x : summand φ F h) :
    (summandMap φ F f h).hom x = (F.map (overHom U f h)).hom x :=
  rfl

private lemma summandMap_id (F : PresheafOfModules.{v} S) {V : Cᵒᵖ}
    (h : Shrink.{v} (V.unop ⟶ U)) :
    summandMap φ F (𝟙 V) h ≫
      (ModuleCat.restrictScalars (R.map (𝟙 V)).hom).map
        (eqToHom (congrArg (summand φ F) (compHom_id U h))) =
      (ModuleCat.restrictScalarsId'App (R.map (𝟙 V)).hom
        (congrArg RingCat.Hom.hom (R.map_id V)) _).inv := by
  have heq : overHom U (𝟙 V) h ≫ eqToHom (congrArg (overObj U) (compHom_id U h)) =
      𝟙 (overObj U h) := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    simp [overHom]
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
  exact (eqToHom_summand_apply φ F (compHom_id U h) ((F.map (overHom U (𝟙 V) h)).hom x)).trans
    ((F.map_comp_apply _ _ x).symm.trans ((F.congr_map_apply heq x).trans (by
      simp only [F.map_id, ModuleCat.restrictScalarsId'_inv_app]
      rfl)))

private lemma summandMap_comp (F : PresheafOfModules.{v} S) {V W Z : Cᵒᵖ}
    (f : V ⟶ W) (g : W ⟶ Z) (h : Shrink.{v} (V.unop ⟶ U)) :
    summandMap φ F (f ≫ g) h ≫
      (ModuleCat.restrictScalars (R.map (f ≫ g)).hom).map
        (eqToHom (congrArg (summand φ F) (compHom_comp U f g h))) =
      summandMap φ F f h ≫
        (ModuleCat.restrictScalars (R.map f).hom).map
          (summandMap φ F g (compHom U f h)) ≫
        (ModuleCat.restrictScalarsComp'App (R.map f).hom (R.map g).hom (R.map (f ≫ g)).hom
          (congrArg RingCat.Hom.hom (R.map_comp f g)) _).inv := by
  have heq : overHom U (f ≫ g) h ≫ eqToHom (congrArg (overObj U) (compHom_comp U f g h)) =
      overHom U f h ≫ overHom U g (compHom U f h) := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    simp [overHom]
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
  exact (eqToHom_summand_apply φ F (compHom_comp U f g h)
    ((F.map (overHom U (f ≫ g) h)).hom x)).trans
    ((F.map_comp_apply _ _ x).symm.trans ((F.congr_map_apply heq x).trans (F.map_comp_apply _ _ x)))

@[reassoc]
private lemma summandMap_naturality {F G : PresheafOfModules.{v} S} (α : F ⟶ G)
    {V W : Cᵒᵖ} (f : V ⟶ W) (h : Shrink.{v} (V.unop ⟶ U)) :
    summandMap φ F f h ≫
      (ModuleCat.restrictScalars (R.map f).hom).map
        ((ModuleCat.restrictScalars ((inv φ).app (overObj U (compHom U f h))).hom).map
          (α.app (overObj U (compHom U f h)))) =
      (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).map (α.app (overObj U h)) ≫
        summandMap φ G f h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : summand φ F h) ↦ ?_)
  exact PresheafOfModules.naturality_apply α (overHom U f h) x

/-- The extension of a presheaf to `V : Cᵒᵖ`, as the coproduct over `V.unop ⟶ U`. -/
private abbrev obj (F : PresheafOfModules.{v} S) (V : Cᵒᵖ) : ModuleCat.{v} (R.obj V) :=
  ∐ summand φ F (V := V)

private lemma eqToHom_summand_comp_ι (F : PresheafOfModules.{v} S) {V : Cᵒᵖ}
    {h₁ h₂ : Shrink.{v} (V.unop ⟶ U)} (e : h₁ = h₂) :
    eqToHom (congrArg (summand φ F) e) ≫ Limits.Sigma.ι (summand φ F) h₂ =
      Limits.Sigma.ι (summand φ F) h₁ := by
  subst e
  simp

private def map (F : PresheafOfModules.{v} S) {V W : Cᵒᵖ} (f : V ⟶ W) :
    obj φ F V ⟶ (ModuleCat.restrictScalars (R.map f).hom).obj (obj φ F W) :=
  Limits.Sigma.desc fun h ↦
    summandMap φ F f h ≫
      (ModuleCat.restrictScalars (R.map f).hom).map (Limits.Sigma.ι (summand φ F) (compHom U f h))

/-- Extension by zero of a presheaf of modules from `Over U` to `C`. -/
private def presheaf (F : PresheafOfModules.{v} S) : PresheafOfModules.{v} R where
  obj := obj φ F
  map := map φ F
  map_id V := Limits.Sigma.hom_ext _ _ fun h ↦ by
    rw [map, Limits.Sigma.ι_comp_desc, ← eqToHom_summand_comp_ι φ F (compHom_id U h),
      (ModuleCat.restrictScalars _).map_comp, ← Category.assoc, summandMap_id,
      ← ModuleCat.restrictScalarsId'App_inv_naturality, ModuleCat.restrictScalarsId'_inv_app]
  map_comp {V W Z} f g := Limits.Sigma.hom_ext _ _ fun h ↦ by
    have hι : Limits.Sigma.ι (summand φ F) (compHom U (f ≫ g) h) =
        eqToHom (congrArg (summand φ F) (compHom_comp U f g h)) ≫
          Limits.Sigma.ι (summand φ F) (compHom U g (compHom U f h)) :=
      (eqToHom_summand_comp_ι φ F (compHom_comp U f g h)).symm
    rw [map, Limits.Sigma.ι_comp_desc, hι, (ModuleCat.restrictScalars _).map_comp, ← Category.assoc,
      summandMap_comp]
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

private def restrictObjMap (F : PresheafOfModules.{v} S) (X : (Over U)ᵒᵖ) :
    F.obj X ⟶ (ModuleCat.restrictScalars (φ.app X).hom).obj
      (summand φ F (V := op X.unop.left) (shrinkHom U X)) :=
  F.map (eqToHom (overObj_shrinkHom U X).symm) ≫
    (ModuleCat.restrictScalarsComp'App (φ.app X).hom
      ((inv φ).app (overObj U (shrinkHom U X))).hom _
      (congrArg RingCat.Hom.hom (map_eqToHom_overObj_shrinkHom φ X)) _).hom

private def restrictHom {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (α : presheaf φ F ⟶ M) :
    F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M where
  app X :=
    restrictObjMap φ F X ≫
      (ModuleCat.restrictScalars (φ.app X).hom).map
        (Limits.Sigma.ι (summand φ F (V := op X.unop.left)) (shrinkHom U X) ≫
          α.app (op X.unop.left))
  naturality {X Y} f := by
    have hf : compHom U ((Over.forget U).op.map f) (shrinkHom U X) = shrinkHom U Y := by
      simp [compHom, shrinkHom]
    have h1 : eqToHom (overObj_shrinkHom U X).symm ≫ overHom U ((Over.forget U).op.map f)
        (shrinkHom U X) ≫ eqToHom (congrArg (overObj U) hf) =
        f ≫ eqToHom (overObj_shrinkHom U Y).symm := by
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      simp [overHom]
    have hdesc : Limits.Sigma.ι (summand φ F (V := op X.unop.left)) (shrinkHom U X) ≫
        map φ F ((Over.forget U).op.map f) =
        summandMap φ F ((Over.forget U).op.map f) (shrinkHom U X) ≫
          (ModuleCat.restrictScalars (R.map ((Over.forget U).op.map f)).hom).map
            (eqToHom (congrArg (summand φ F (V := op Y.unop.left)) hf)) ≫
          (ModuleCat.restrictScalars (R.map ((Over.forget U).op.map f)).hom).map
            (Limits.Sigma.ι (summand φ F (V := op Y.unop.left)) (shrinkHom U Y)) := by
      rw [← (ModuleCat.restrictScalars _).map_comp,
        eqToHom_summand_comp_ι φ F (V := op Y.unop.left) hf]
      exact Limits.Sigma.ι_comp_desc _ _
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : F.obj X) ↦ ?_)
    let y : summand φ F (V := op X.unop.left) (shrinkHom U X) := (restrictObjMap φ F X).hom x
    have hnat := PresheafOfModules.naturality_apply α ((Over.forget U).op.map f)
      ((Limits.Sigma.ι (summand φ F (V := op X.unop.left)) (shrinkHom U X)).hom y)
    have hdesc_apply := congrArg (fun k ↦ k.hom y) hdesc
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, summandMap_hom_apply] at hdesc_apply
    have hmap : (map φ F ((Over.forget U).op.map f)).hom
        ((Limits.Sigma.ι (summand φ F (V := op X.unop.left)) (shrinkHom U X)).hom y) =
        (Limits.Sigma.ι (summand φ F (V := op Y.unop.left)) (shrinkHom U Y)).hom
          ((restrictObjMap φ F Y).hom ((F.map f).hom x)) := by
      have heq : (eqToHom (congrArg (summand φ F (V := op Y.unop.left)) hf)).hom
          ((F.map (overHom U ((Over.forget U).op.map f) (shrinkHom U X))).hom
            ((F.map (eqToHom (overObj_shrinkHom U X).symm)).hom x)) =
          (F.map (eqToHom (overObj_shrinkHom U Y).symm)).hom ((F.map f).hom x) :=
        (eqToHom_summand_apply φ F (V := op Y.unop.left) hf _).trans
          ((F.map_comp_apply _ _ _).symm.trans ((F.map_comp_apply _ _ x).symm.trans
            ((F.congr_map_apply h1 x).trans (F.map_comp_apply _ _ x))))
      exact hdesc_apply.trans
        (congrArg (Limits.Sigma.ι (summand φ F (V := op Y.unop.left)) (shrinkHom U Y)).hom heq)
    exact (congrArg (α.app (op Y.unop.left)).hom hmap).symm.trans hnat

@[simp]
private lemma restrictHom_app {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (α : presheaf φ F ⟶ M) (X : (Over U)ᵒᵖ) :
    (restrictHom φ α).app X =
      restrictObjMap φ F X ≫
        (ModuleCat.restrictScalars (φ.app X).hom).map
          (Limits.Sigma.ι (summand φ F (V := op X.unop.left)) (shrinkHom U X) ≫
            α.app (op X.unop.left)) :=
  rfl

private def extendSummand {F : PresheafOfModules.{v} S} {M : PresheafOfModules.{v} R}
    (β : F ⟶ (PresheafOfModules.pushforward.{v} φ).obj M) {V : Cᵒᵖ}
    (h : Shrink.{v} (V.unop ⟶ U)) :
    summand φ F h ⟶ M.obj V :=
  (ModuleCat.restrictScalars ((inv φ).app (overObj U h)).hom).map (β.app (overObj U h)) ≫
    (ModuleCat.restrictScalarsComp'App ((inv φ).app (overObj U h)).hom
      (φ.app (overObj U h)).hom (RingHom.id (R.obj V))
      (congrArg RingCat.Hom.hom (NatTrans.congr_app (IsIso.inv_hom_id φ) (overObj U h)).symm)
      _).inv ≫
    (ModuleCat.restrictScalarsId'App (RingHom.id (R.obj V)) rfl _).hom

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
    exact PresheafOfModules.naturality_apply β (overHom U f h) x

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
    have hsh := shrinkHom_overObj U h
    have hι : Limits.Sigma.ι (summand φ F (V := V)) (shrinkHom U (overObj U h)) =
        eqToHom (congrArg (summand φ F (V := V)) hsh) ≫ Limits.Sigma.ι (summand φ F (V := V)) h :=
      (eqToHom_summand_comp_ι φ F hsh).symm
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : F.obj (overObj U h)) ↦ ?_)
    let y : summand φ F (V := V) (shrinkHom U (overObj U h)) :=
      (restrictObjMap φ F (overObj U h)).hom x
    have hι_apply := congrArg (fun k ↦ k.hom y) hι
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hι_apply
    have hy : (Limits.Sigma.ι (summand φ F (V := V)) (shrinkHom U (overObj U h))).hom y =
        (Limits.Sigma.ι (summand φ F (V := V)) h).hom x := by
      rw [hι_apply, eqToHom_summand_apply φ F hsh]
      exact congrArg (Limits.Sigma.ι (summand φ F (V := V)) h).hom
        ((F.map_comp_apply _ _ x).symm.trans (by
          rw [eqToHom_trans, eqToHom_refl, F.map_id]
          rfl))
    exact congrArg (α.app V).hom hy
  right_inv β := PresheafOfModules.hom_ext fun X ↦ by
    simp only [restrictHom_app, extendHom_app, extendApp, Limits.Sigma.ι_comp_desc]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : F.obj X) ↦ ?_)
    have hnat := PresheafOfModules.naturality_apply β (eqToHom (overObj_shrinkHom U X).symm) x
    have hf : (Over.forget U).op.map (eqToHom (overObj_shrinkHom U X).symm) =
        𝟙 (op X.unop.left) :=
      (eqToHom_map (Over.forget U).op (overObj_shrinkHom U X).symm).trans (eqToHom_refl _ _)
    exact hnat.trans ((M.congr_map_apply hf _).trans
      (congrArg (fun k ↦ k.hom ((β.app X).hom x)) (M.map_id (op X.unop.left))))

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
          rfl
      homEquiv_naturality_right {F M M'} α β := PresheafOfModules.hom_ext fun X ↦ by
        simp only [homEquiv, comp_app]
        rfl }

/-- The discrete diagram of summands at `V : Cᵒᵖ`, as a functor from `PresheafOfModules.{v} S`. -/
private def diagramFunctor (V : Cᵒᵖ) :
    PresheafOfModules.{v} S ⥤ Discrete (Shrink.{v} (V.unop ⟶ U)) ⥤ ModuleCat.{v} (R.obj V) where
  obj F := Discrete.functor (summand φ F)
  map α := Discrete.natTrans fun h ↦
    (ModuleCat.restrictScalars ((inv φ).app (overObj U h.as)).hom).map (α.app (overObj U h.as))
  map_id F := NatTrans.ext (funext fun ⟨h⟩ ↦ by simp [Discrete.natTrans_app])
  map_comp α β := NatTrans.ext (funext fun ⟨h⟩ ↦ by simp [Discrete.natTrans_app])

/-- Evaluating extension by zero at `V` is taking the coproduct of `diagramFunctor φ V`. -/
private def evaluationIsoColim (V : Cᵒᵖ) :
    functor.{v} φ ⋙ PresheafOfModules.evaluation R V ≅ diagramFunctor φ V ⋙ colim :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    simp only [Iso.refl_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [∀ X : C, Small.{v} (X ⟶ U)] in
private lemma isEquivalence_restrictScalars_inv (X : (Over U)ᵒᵖ) :
    (ModuleCat.restrictScalars.{v} ((inv φ).app X).hom).IsEquivalence :=
  ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
    (asIso ((inv φ).app X)).ringCatIsoToRingEquiv

private def diagramEvaluationIso (V : Cᵒᵖ) (h : Discrete (Shrink.{v} (V.unop ⟶ U))) :
    diagramFunctor φ V ⋙ (CategoryTheory.evaluation _ _).obj h ≅
      PresheafOfModules.evaluation S (overObj U h.as) ⋙
        ModuleCat.restrictScalars ((inv φ).app (overObj U h.as)).hom :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    simp [diagramFunctor]
    rfl

private instance diagramFunctor_preservesFiniteLimits (V : Cᵒᵖ) :
    PreservesFiniteLimits (diagramFunctor.{v} φ V) :=
  preservesFiniteLimits_of_evaluation _ fun h ↦ by
    have := isEquivalence_restrictScalars_inv.{v} φ (overObj U h.as)
    exact preservesFiniteLimits_of_natIso (diagramEvaluationIso φ V h).symm

private instance diagramFunctor_preservesLimitsOfShape (V : Cᵒᵖ) {J : Type*} [Category* J]
    [Small.{v} J] :
    PreservesLimitsOfShape J (diagramFunctor.{v} φ V) :=
  preservesLimitsOfShape_of_evaluation _ _ fun h ↦ by
    have := isEquivalence_restrictScalars_inv.{v} φ (overObj U h.as)
    exact preservesLimitsOfShape_of_natIso (diagramEvaluationIso φ V h).symm

private instance evaluation_preservesFiniteLimits (V : Cᵒᵖ) :
    PreservesFiniteLimits (functor.{v} φ ⋙ PresheafOfModules.evaluation R V) := by
  have : HasExactColimitsOfShape (Discrete (Shrink.{v} (V.unop ⟶ U))) (ModuleCat.{v} (R.obj V)) :=
    HasExactColimitsOfShape.domain_of_functor _
      (forget₂ (ModuleCat.{v} (R.obj V)) AddCommGrpCat.{v})
  exact preservesFiniteLimits_of_natIso (evaluationIsoColim φ V).symm

private instance preservesFiniteLimits_functor : PreservesFiniteLimits (functor.{v} φ) where
  preservesFiniteLimits _J _ _ :=
    { preservesLimit {_K} :=
        { preserves hc := ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _
            fun V ↦ isLimitOfPreserves (functor.{v} φ ⋙ PresheafOfModules.evaluation R V) hc⟩ } }

private lemma preservesLimitsOfSize_functor [∀ X : C, Finite (X ⟶ U)] :
    PreservesLimitsOfSize.{v, v} (functor.{v} φ) where
  preservesLimitsOfShape {J} _ :=
    { preservesLimit {_K} :=
        { preserves hc := ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun V ↦ by
            have : Finite (Shrink.{v} (V.unop ⟶ U)) :=
              Finite.of_equiv _ (equivShrink (V.unop ⟶ U))
            have : HasFiniteBiproducts (ModuleCat.{v} (R.obj V)) :=
              Abelian.hasFiniteBiproducts
            have : PreservesLimitsOfShape J
                (colim (J := Discrete (Shrink.{v} (V.unop ⟶ U)))
                  (C := ModuleCat.{v} (R.obj V))) :=
              preservesLimitsOfShape_of_natIso
                (HasBiproductsOfShape.colimIsoLim (J := Shrink.{v} (V.unop ⟶ U))
                  (C := ModuleCat.{v} (R.obj V))).symm
            have : PreservesLimitsOfShape J (functor.{v} φ ⋙ PresheafOfModules.evaluation R V) :=
              preservesLimitsOfShape_of_natIso (evaluationIsoColim φ V).symm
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
    PreservesLimitsOfSize.{v, v} (PresheafOfModules.pullback.{v} φ) where
  preservesLimitsOfShape :=
    have := ExtensionByZero.preservesLimitsOfSize_functor.{v} φ
    preservesLimitsOfShape_of_natIso
      ((ExtensionByZero.adjunction.{v} φ).leftAdjointUniq
        (PresheafOfModules.pullbackPushforwardAdjunction.{v} φ))

end

end PresheafOfModules
