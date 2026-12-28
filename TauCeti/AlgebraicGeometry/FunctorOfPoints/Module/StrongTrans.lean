/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Category.ULift
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Evaluation
public import TauCeti.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Family

/-!
# Modules over a functor as strong transformations

Let `F : (CommAlgCat R)ᵒᵖᵒᵖ ⥤ Type u` be a presheaf on the algebraic affine site. Viewing each set
of points `F(A)` as a discrete category makes `F` a pseudofunctor `Pseudofunctor.ofPresheaf F` on
`(CommAlgCat R)ᵒᵖ` with values in `Cat`. A strong transformation from it to the module
pseudofunctor `CommAlgCat.moduleFamily R` assigns an `A`-module to every point `x ∈ F(A)`, and its
naturality isomorphisms along `φ : A ⟶ B` are isomorphisms `M_{F(φ) x} ≅ B ⊗_A M_x`, subject to
the unit and composition coherence of strong transformations. These are exactly the data and
conditions of a module over `F` (`TauCeti.FunctorOfPoints.Module`), with base change isomorphisms
the inverses of the naturality isomorphisms, and morphisms of modules are the modifications.

## Main definitions

* `TauCeti.FunctorOfPoints.Module.toStrongTrans`, `TauCeti.FunctorOfPoints.Module.ofStrongTrans`:
  the strong transformation of a module and the module of a strong transformation.
* `TauCeti.FunctorOfPoints.Module.toStrongTransOfStrongTransIso`: the strong transformation of the
  module of a strong transformation `η` is isomorphic to `η`.
* `TauCeti.FunctorOfPoints.Module.moduleEquivStrongTrans`: the equivalence between `Module F` and
  the category of strong transformations from `Pseudofunctor.ofPresheaf F` to
  `CommAlgCat.moduleFamily R`.

## Implementation notes

The module pseudofunctor takes values in `Cat.{u, u + 1}`, so the discrete pseudofunctor is
`Pseudofunctor.ofPresheaf.{u + 1} F`, whose fibres are the discrete categories on `F(A)` with
objects lifted to `Type (u + 1)`. Its fibres are discrete (`IsDiscrete`), so the component functors
of a strong transformation out of it send every morphism to an `eqToHom`
(`Functor.map_eq_eqToHom_of_isDiscrete`).

Mathlib's identity and composition isomorphisms of `CommRingCat.moduleCatExtendScalarsPseudofunctor`
are `ModuleCat.extendScalarsId` and `ModuleCat.extendScalarsComp`, while the cocycle conditions of
`Module F` use `ModuleCat.extendScalarsId'` and `ModuleCat.extendScalarsComp'` along the equalities
`(𝟙 A).hom = RingHom.id A` and `(φ ≫ ψ).hom = ψ.hom.comp φ.hom`, which hold by `rfl`. The two
forms are compared once for each direction (`Module.baseChange_inv_comp_extendScalarsId`,
`Module.baseChange_inv_comp_extendScalarsComp` and the conditions of `Module.ofStrongTrans`). Their
types agree only up to unfolding, so these comparisons use `erw` and close an `eqToHom` along an
equality of definitionally equal objects.
-/

public section

open CategoryTheory Opposite Bicategory Pseudofunctor.StrongTrans

universe u

namespace TauCeti

variable {R : Type u} [CommRing R]

namespace FunctorOfPoints

attribute [local instance] uliftCategory

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- The unit condition of a module, in terms of the inverse of the base change isomorphism and
Mathlib's unitor `ModuleCat.extendScalarsId`. -/
lemma baseChange_inv_comp_extendScalarsId (M : Module F) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) :
    (M.baseChange (𝟙 A) x).inv ≫ (ModuleCat.extendScalarsId A).hom.app (M.obj x) =
      eqToHom (congrArg M.obj (by simp)) := by
  have h := M.baseChange_id x
  -- `erw`: `extendScalarsId'` is stated for `(𝟙 A).hom`, which is `RingHom.id A` only up to
  -- unfolding.
  erw [ModuleCat.extendScalarsId'_hom_app] at h
  refine (Iso.inv_comp_eq _).2 ?_
  rw [h]
  simp only [eqToHom_trans, Category.assoc]
  -- The remaining `eqToHom` is along an equality of definitionally equal objects.
  exact (Category.comp_id _).symm

/-- The cocycle condition of a module, in terms of the inverses of the base change isomorphisms
and Mathlib's compositor `ModuleCat.extendScalarsComp`. -/
lemma baseChange_inv_comp_extendScalarsComp (M : Module F) {A B C : CommAlgCat.{u} R}
    (φ : A ⟶ B) (ψ : B ⟶ C) (x : F.obj (op (op A))) :
    (M.baseChange (φ ≫ ψ) x).inv ≫
      (ModuleCat.extendScalarsComp (φ.hom : A →+* B) (ψ.hom : B →+* C)).hom.app (M.obj x) =
      eqToHom (congrArg M.obj (by simp)) ≫
        (M.baseChange ψ (F.map φ.op.op x)).inv ≫
          (ModuleCat.extendScalars (ψ.hom : B →+* C)).map (M.baseChange φ x).inv := by
  have h := M.baseChange_comp φ ψ x
  -- `erw`: `extendScalarsComp'` is stated for `(φ ≫ ψ).hom`, which is the composite of the ring
  -- maps only up to unfolding.
  erw [ModuleCat.extendScalarsComp'_hom_app] at h
  refine (Iso.inv_comp_eq _).2 ?_
  rw [h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  -- The remaining `eqToHom` is along an equality of definitionally equal objects.
  exact (Category.comp_id _).symm

/-- The component at `X` of the strong transformation of a module `M`: the functor on the
discrete category of points of `F` at `X` sending `x` to `M_x`. -/
-- The body is exposed so that the characterising lemmas below, and those of the definitions
-- built from it, can state the values of its components.
@[expose]
noncomputable def strongTransApp (M : Module F) (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    (Pseudofunctor.ofPresheaf.{u + 1} F).obj X ⟶ (CommAlgCat.moduleFamily R).obj X :=
  (ULift.downFunctor ⋙ Discrete.functor (fun x ↦ M.obj x)).toCatHom

@[simp]
lemma strongTransApp_toFunctor_obj (M : Module F) (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} F).obj X) :
    (M.strongTransApp X).toFunctor.obj x = M.obj x.down.as :=
  (rfl)

/-- The naturality isomorphisms of the strong transformation of a module `M`: the inverses of
the base change isomorphisms of `M`. -/
noncomputable def strongTransNaturality (M : Module F)
    {X Y : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y) :
    (Pseudofunctor.ofPresheaf.{u + 1} F).map f ≫ M.strongTransApp Y ≅
      M.strongTransApp X ≫ (CommAlgCat.moduleFamily R).map f :=
  Cat.Hom.isoMk (IsDiscrete.natIso fun x ↦ (M.baseChange f.as.unop.unop x.down.as).symm)

/-- The strong transformation from `Pseudofunctor.ofPresheaf F` to the module pseudofunctor given
by a module over `F`; its naturality isomorphisms are the inverses of the base change
isomorphisms. -/
-- The body is exposed so that the characterising lemmas below, and those of the definitions
-- built from it, can state the values of its components.
@[expose]
noncomputable def toStrongTrans (M : Module F) :
    Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R where
  app := M.strongTransApp
  naturality := M.strongTransNaturality
  naturality_naturality :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete _ _ _ M.strongTransNaturality
  naturality_id X := by
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
      _ _ _ (fun x ↦ ?_)
    -- `erw`: the source of `M.strongTransApp X` is a fibre of `ofPresheaf`, which is the lifted
    -- discrete category only up to unfolding `Cat.of`.
    erw [Functor.map_eq_eqToHom_of_isDiscrete]
    exact M.baseChange_inv_comp_extendScalarsId x.down.as
  naturality_comp f g := by
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators
      _ _ _ _ _ (fun x ↦ ?_)
    -- `erw`: as for `naturality_id`.
    erw [Functor.map_eq_eqToHom_of_isDiscrete]
    exact M.baseChange_inv_comp_extendScalarsComp f.as.unop.unop g.as.unop.unop x.down.as

@[simp]
lemma toStrongTrans_app (M : Module F) (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    M.toStrongTrans.app X = M.strongTransApp X :=
  (rfl)

/-- The naturality isomorphisms of `M.toStrongTrans` are the inverses of the base change
isomorphisms of `M`. -/
@[simp]
lemma toStrongTrans_naturality_hom_app (M : Module F)
    {X Y : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} F).obj X) :
    (M.toStrongTrans.naturality f).hom.toNatTrans.app x =
      (M.baseChange f.as.unop.unop x.down.as).inv :=
  (rfl)

@[simp]
lemma toStrongTrans_naturality_inv_app (M : Module F)
    {X Y : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} F).obj X) :
    (M.toStrongTrans.naturality f).inv.toNatTrans.app x =
      (M.baseChange f.as.unop.unop x.down.as).hom :=
  (rfl)

/-- The module over `F` given by a strong transformation from `Pseudofunctor.ofPresheaf F` to the
module pseudofunctor: its module at `x` is the value of the component functor at `x`, and its
base change isomorphisms are the inverses of the naturality isomorphisms. -/
-- The body is exposed so that the characterising lemmas below, and those of the definitions
-- built from it, can state the values of its components.
@[expose]
noncomputable def ofStrongTrans
    (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R) :
    Module F where
  obj {A} x := (η.app ⟨op (op A)⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv _).symm x)
  baseChange {A B} φ x := ((Cat.Hom.toNatIso (η.naturality ⟨φ.op.op⟩)).app
    ((Pseudofunctor.ofPresheaf.objEquiv _).symm x)).symm
  baseChange_id {A} x := by
    -- `erw`: the naturality isomorphisms are indexed by `⟨φ.op.op⟩`, which is an identity of
    -- `LocallyDiscrete` only up to unfolding.
    erw [Iso.symm_hom, Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.naturality_id_inv_app, ModuleCat.extendScalarsId'_hom_app]
    simp only [Functor.map_eq_eqToHom_of_isDiscrete]
    -- The `eqToHom` inserted by `extendScalarsId'_hom_app` is along an equality that holds by
    -- `rfl`, so it is an identity.
    exact ((Category.assoc _ _ _).trans (Category.id_comp _)).symm
  baseChange_comp {A B C} φ ψ x := by
    have h := Pseudofunctor.StrongTrans.naturality_comp_inv_app η
      (⟨φ.op.op⟩ : (⟨op (op A)⟩ : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) ⟶ ⟨op (op B)⟩)
      (⟨ψ.op.op⟩ : (⟨op (op B)⟩ : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) ⟶ ⟨op (op C)⟩)
      ((Pseudofunctor.ofPresheaf.objEquiv _).symm x)
    -- `erw`: as for `baseChange_id`, with a composite of `LocallyDiscrete`.
    erw [Iso.symm_hom, Iso.app_inv, Cat.Hom.toNatIso_inv, h, ModuleCat.extendScalarsComp'_hom_app]
    simp only [Iso.symm_hom, Iso.app_inv, Cat.Hom.toNatIso_inv,
      Functor.map_eq_eqToHom_of_isDiscrete]
    -- As for `baseChange_id`, the inserted `eqToHom` is an identity.
    exact (Category.id_comp _).symm

@[simp]
lemma ofStrongTrans_obj (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (ofStrongTrans η).obj x =
      (η.app ⟨op (op A)⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv _).symm x) :=
  (rfl)

@[simp]
lemma ofStrongTrans_baseChange_hom
    (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R) {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : F.obj (op (op A))) :
    ((ofStrongTrans η).baseChange φ x).hom =
      (η.naturality ⟨φ.op.op⟩).inv.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv _).symm x) :=
  (rfl)

@[simp]
lemma ofStrongTrans_baseChange_inv
    (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R) {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : F.obj (op (op A))) :
    ((ofStrongTrans η).baseChange φ x).inv =
      (η.naturality ⟨φ.op.op⟩).hom.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv _).symm x) :=
  (rfl)

/-- Compatibility of a morphism of modules with the inverses of the base change isomorphisms. -/
@[reassoc]
lemma Hom.app_comp_baseChange_inv {M N : Module F} (f : M ⟶ N) {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : F.obj (op (op A))) :
    f.app (F.map φ.op.op x) ≫ (N.baseChange φ x).inv =
      (M.baseChange φ x).inv ≫ (ModuleCat.extendScalars (φ.hom : A →+* B)).map (f.app x) := by
  rw [Iso.comp_inv_eq, Category.assoc, Hom.naturality, Iso.inv_hom_id_assoc]

/-- The modification between strong transformations induced by a morphism of modules. -/
noncomputable def toStrongTransMap {M N : Module F} (f : M ⟶ N) :
    M.toStrongTrans ⟶ N.toStrongTrans :=
  homOfNatTrans (fun _ ↦ IsDiscrete.natTrans fun x ↦ f.app x.down.as) fun _ _ g x ↦ by
    rw [naturalityObjIso_hom, naturalityObjIso_hom, toStrongTrans_naturality_hom_app,
      toStrongTrans_naturality_hom_app]
    exact Hom.app_comp_baseChange_inv f g.as.unop.unop x.down.as

@[simp]
lemma toStrongTransMap_as_app_toNatTrans_app {M N : Module F} (f : M ⟶ N)
    (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} F).obj X) :
    ((toStrongTransMap f).as.app X).toNatTrans.app x = f.app x.down.as :=
  NatTrans.congr_app (homOfNatTrans_as_app _ _ X) x

variable (F) in
/-- Modules over `F` as strong transformations from `Pseudofunctor.ofPresheaf F` to the module
pseudofunctor. -/
-- The body is exposed so that its object and morphism maps can be stated, for instance in the
-- components of `strongTransUnitIso`.
@[expose, simps]
noncomputable def toStrongTransFunctor :
    Module F ⥤ (Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R) where
  obj := toStrongTrans
  map := toStrongTransMap
  map_id M := by
    ext X x
    exact toStrongTransMap_as_app_toNatTrans_app (𝟙 M) X x
  map_comp f g := by
    ext X x
    refine Eq.trans ?_ (Cat.Hom₂.comp_app _ _ _).symm
    simp only [toStrongTransMap_as_app_toNatTrans_app, comp_app]
    rfl

/-- The morphism of modules induced by a modification of strong transformations. -/
noncomputable def ofStrongTransMap
    {η θ : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R} (Γ : η ⟶ θ) :
    ofStrongTrans η ⟶ ofStrongTrans θ where
  app {A} x := (Γ.as.app ⟨op (op A)⟩).toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv _).symm x)
  naturality φ x := by
    have h := congrArg (fun t ↦ (η.naturality ⟨φ.op.op⟩).inv.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv _).symm x) ≫ t ≫
      (θ.naturality ⟨φ.op.op⟩).inv.toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv _).symm x))
      (Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom Γ ⟨φ.op.op⟩
        ((Pseudofunctor.ofPresheaf.objEquiv _).symm x))
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Cat.Hom.inv_hom_id_toNatTrans_app_assoc] at h
    exact h.symm

@[simp]
lemma ofStrongTransMap_app {η θ : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R}
    (Γ : η ⟶ θ) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (ofStrongTransMap Γ).app x =
      (Γ.as.app ⟨op (op A)⟩).toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv _).symm x) :=
  (rfl)

variable (F) in
/-- The functor from strong transformations to modules over `F`. -/
-- The body is exposed for the same reason as that of `toStrongTransFunctor`.
@[expose, simps]
noncomputable def ofStrongTransFunctor :
    (Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R) ⥤ Module F where
  obj := ofStrongTrans
  map := ofStrongTransMap

variable (F) in
/-- The unit isomorphism: a module is recovered from its strong transformation. -/
noncomputable def strongTransUnitIso :
    𝟭 (Module F) ≅ toStrongTransFunctor F ⋙ ofStrongTransFunctor F :=
  NatIso.ofComponents (fun M ↦ isoMk (fun _ ↦ Iso.refl _) (fun _ _ ↦ by
    -- `erw`: the objects of the two modules agree only up to unfolding.
    erw [CategoryTheory.Functor.map_id, Category.id_comp]))
    fun f ↦ by
      refine hom_ext fun x ↦ ?_
      have h : (ofStrongTransMap (toStrongTransMap f)).app x = f.app x :=
        (ofStrongTransMap_app _ x).trans (toStrongTransMap_as_app_toNatTrans_app f _ _)
      -- The objects of the two identities agree with those of `f.app x` only up to unfolding, so
      -- `rw` does not find the composites.
      exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)

/-- A strong transformation is recovered from its module: the components are identities. -/
noncomputable def toStrongTransOfStrongTransIso
    (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R) :
    toStrongTrans (ofStrongTrans η) ≅ η :=
  isoOfNatIso (fun _ ↦ IsDiscrete.natIso fun _ ↦ Iso.refl _) fun _ _ f x ↦ by
    rw [naturalityObjIso_hom, naturalityObjIso_hom]
    -- `erw`: the objects of the two modules agree only up to unfolding.
    erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    -- Both sides are the naturality isomorphism of `η`: the base change isomorphism of
    -- `ofStrongTrans η` is by definition its inverse.
    rfl

@[simp]
lemma toStrongTransOfStrongTransIso_hom_as_app_toNatTrans_app
    (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R)
    (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} F).obj X) :
    ((toStrongTransOfStrongTransIso η).hom.as.app X).toNatTrans.app x =
      𝟙 ((η.app X).toFunctor.obj x) := by
  rw [toStrongTransOfStrongTransIso, isoOfNatIso_hom_as_app]
  rfl

@[simp]
lemma toStrongTransOfStrongTransIso_inv_as_app_toNatTrans_app
    (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R)
    (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} F).obj X) :
    ((toStrongTransOfStrongTransIso η).inv.as.app X).toNatTrans.app x =
      𝟙 ((η.app X).toFunctor.obj x) := by
  rw [toStrongTransOfStrongTransIso, isoOfNatIso_inv_as_app]
  rfl

variable (F) in
/-- The counit isomorphism: a strong transformation is recovered from its module. -/
noncomputable def strongTransCounitIso :
    ofStrongTransFunctor F ⋙ toStrongTransFunctor F ≅
      𝟭 (Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R) :=
  NatIso.ofComponents toStrongTransOfStrongTransIso
    fun Γ ↦ by
      ext X x
      have h : ((toStrongTransMap (ofStrongTransMap Γ)).as.app X).toNatTrans.app x =
          (Γ.as.app X).toNatTrans.app x :=
        toStrongTransMap_as_app_toNatTrans_app _ X x
      refine (Cat.Hom₂.comp_app _ _ _).trans (Eq.trans ?_ (Cat.Hom₂.comp_app _ _ _).symm)
      simp only [toStrongTransOfStrongTransIso_hom_as_app_toNatTrans_app]
      -- As for `strongTransUnitIso`, the identities are absorbed up to unfolding.
      exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

variable (F) in
/-- Modules over `F` are equivalent to strong transformations from `F`, viewed as a pseudofunctor
to discrete categories, to the module pseudofunctor. -/
noncomputable def moduleEquivStrongTrans :
    Module F ≌ (Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R) :=
  .mk (toStrongTransFunctor F) (ofStrongTransFunctor F) (strongTransUnitIso F)
    (strongTransCounitIso F)

@[simp]
lemma strongTransUnitIso_hom_app_app (M : Module F) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : ((strongTransUnitIso F).hom.app M).app x = 𝟙 (M.obj x) :=
  (rfl)

@[simp]
lemma strongTransUnitIso_inv_app_app (M : Module F) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : ((strongTransUnitIso F).inv.app M).app x = 𝟙 (M.obj x) :=
  (rfl)

@[simp]
lemma strongTransCounitIso_hom_app_as_app_toNatTrans_app
    (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R)
    (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} F).obj X) :
    (((strongTransCounitIso F).hom.app η).as.app X).toNatTrans.app x =
      𝟙 ((η.app X).toFunctor.obj x) :=
  toStrongTransOfStrongTransIso_hom_as_app_toNatTrans_app η X x

@[simp]
lemma strongTransCounitIso_inv_app_as_app_toNatTrans_app
    (η : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ CommAlgCat.moduleFamily R)
    (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} F).obj X) :
    (((strongTransCounitIso F).inv.app η).as.app X).toNatTrans.app x =
      𝟙 ((η.app X).toFunctor.obj x) :=
  toStrongTransOfStrongTransIso_inv_as_app_toNatTrans_app η X x

@[simp]
lemma moduleEquivStrongTrans_functor :
    (moduleEquivStrongTrans F).functor = toStrongTransFunctor F :=
  (rfl)

@[simp]
lemma moduleEquivStrongTrans_inverse :
    (moduleEquivStrongTrans F).inverse = ofStrongTransFunctor F :=
  (rfl)

end Module

end FunctorOfPoints

end TauCeti
