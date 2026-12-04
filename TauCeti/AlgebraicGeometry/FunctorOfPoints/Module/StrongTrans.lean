/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Category.ULift
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Category.Cat
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Family

/-!
# Modules over a functor as strong transformations

Let `F : (CommAlgCat R)ᵒᵖᵒᵖ ⥤ Type u` be a presheaf on the algebraic affine site. Viewing each set
of points `F(A)` as a discrete category makes `F` a pseudofunctor `discretePseudofunctor F` on
`(CommAlgCat R)ᵒᵖ` with values in `Cat`. A strong transformation from it to the module
pseudofunctor `CommAlgCat.moduleFamily R` assigns an `A`-module to every point `x ∈ F(A)`, and its
naturality isomorphisms along `φ : A ⟶ B` are isomorphisms `M_{F(φ) x} ≅ B ⊗_A M_x`, subject to
the unit and composition coherence of strong transformations. These are exactly the data and
conditions of a module over `F` (`TauCeti.FunctorOfPoints.Module`), with base change isomorphisms
the inverses of the naturality isomorphisms, and morphisms of modules are the modifications.

## Main definitions

* `TauCeti.FunctorOfPoints.discretePseudofunctor F`: `F` as a pseudofunctor to discrete
  categories.
* `TauCeti.FunctorOfPoints.Module.toStrongTrans`, `TauCeti.FunctorOfPoints.Module.ofStrongTrans`:
  the strong transformation of a module and the module of a strong transformation.
* `TauCeti.FunctorOfPoints.Module.moduleEquivStrongTrans`: the equivalence between `Module F` and
  the category of strong transformations from `discretePseudofunctor F` to
  `CommAlgCat.moduleFamily R`.

## Implementation notes

The module pseudofunctor takes values in `Cat.{u, u + 1}`, whose objects are categories with
objects in `Type (u + 1)` and morphisms in `Type u`. The discrete category on `F(A) : Type u` is
therefore lifted to `ULift.{u + 1} (Discrete (F.obj X))` with Mathlib's `uliftCategory`, which
keeps the morphisms of `Discrete`.

Mathlib's identity and composition isomorphisms of `CommRingCat.moduleCatExtendScalarsPseudofunctor`
are `ModuleCat.extendScalarsId` and `ModuleCat.extendScalarsComp`, while the cocycle conditions of
`Module F` use `ModuleCat.extendScalarsId'` and `ModuleCat.extendScalarsComp'` along equalities of
ring maps that hold by `rfl`. The two forms have definitionally equal but syntactically different
types, so the comparisons below use `erw` and close goals up to definitional unfolding.
-/

@[expose] public section

open CategoryTheory Opposite Bicategory Pseudofunctor.StrongTrans

universe u

namespace TauCeti

variable {R : Type u} [CommRing R]

namespace FunctorOfPoints

attribute [local instance] uliftCategory

section discrete

variable {X : Type u}

/-- Morphisms in a lifted discrete category are unique. -/
lemma hom_ext_of_discrete {a b : ULift.{u + 1} (Discrete X)} (f g : a ⟶ b) :
    f = g :=
  Subsingleton.elim (α := a.down ⟶ b.down) _ _

/-- Objects related by a morphism in a lifted discrete category are equal. -/
lemma eq_of_hom_discrete {a b : ULift.{u + 1} (Discrete X)} (f : a ⟶ b) : a = b :=
  congrArg ULift.up (Discrete.ext (Discrete.eq_of_hom f))

variable {C : Type*} [Category* C]

/-- A functor out of a lifted discrete category sends every morphism to an `eqToHom`. -/
lemma map_eq_eqToHom_of_discrete (P : ULift.{u + 1} (Discrete X) ⥤ C)
    {a b : ULift.{u + 1} (Discrete X)} (g : a ⟶ b) :
    P.map g = eqToHom (congrArg P.obj (eq_of_hom_discrete g)) := by
  obtain rfl := eq_of_hom_discrete g
  obtain rfl : g = 𝟙 a := hom_ext_of_discrete _ _
  simp

/-- A natural transformation between functors out of a lifted discrete category, from its
components. -/
@[simps]
def natTransOfDiscrete {G H : ULift.{u + 1} (Discrete X) ⥤ C}
    (app : ∀ x : X, G.obj ⟨⟨x⟩⟩ ⟶ H.obj ⟨⟨x⟩⟩) : G ⟶ H where
  app x := app x.down.as
  naturality x y f := by
    obtain rfl := eq_of_hom_discrete f
    rw [hom_ext_of_discrete f (𝟙 _)]
    simp

/-- A natural isomorphism between functors out of a lifted discrete category, from its
components. -/
@[simps!]
def natIsoOfDiscrete {G H : ULift.{u + 1} (Discrete X) ⥤ C}
    (app : ∀ x : X, G.obj ⟨⟨x⟩⟩ ≅ H.obj ⟨⟨x⟩⟩) : G ≅ H :=
  NatIso.ofComponents (fun x ↦ app x.down.as)
    (fun f ↦ (natTransOfDiscrete (fun x ↦ (app x).hom)).naturality f)

end discrete

variable (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)

/-- The functor sending `op (op A)` to the discrete category on the points `F(A)`, lifted to
`Cat.{u, u + 1}` to match the universes of the module pseudofunctor. -/
@[simps]
noncomputable def discreteFunctor : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Cat.{u, u + 1} where
  obj X := Cat.of (ULift.{u + 1} (Discrete (F.obj X)))
  map f := (ULift.downFunctor ⋙
    Discrete.functor (fun x ↦ (ULift.up (Discrete.mk (F.map f x)) : ULift.{u + 1} _))).toCatHom
  map_id X := by
    refine Cat.ext (CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y g ↦ ?_))
    · simp
      rfl
    · exact hom_ext_of_discrete _ _
  map_comp f g := by
    refine Cat.ext (CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y g ↦ ?_))
    · simp
    · exact hom_ext_of_discrete _ _

/-- A presheaf `F` on the algebraic affine site, viewed as a pseudofunctor to discrete
categories. -/
noncomputable abbrev discretePseudofunctor :
    LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (discreteFunctor F).toPseudofunctor'

variable {F} in
/-- A point `x ∈ F(A)` as an object of the discrete category `(discretePseudofunctor F).obj A`. -/
abbrev discretePt {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (discretePseudofunctor F).obj ⟨op (op A)⟩ :=
  ULift.up (Discrete.mk x)

namespace Module

variable {F}

/-- The unit condition of a module, in terms of the inverse of the base change isomorphism and
Mathlib's unitor `ModuleCat.extendScalarsId`. -/
lemma baseChange_inv_comp_extendScalarsId (M : Module F) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) :
    (M.baseChange (𝟙 A) x).inv ≫ (ModuleCat.extendScalarsId A).hom.app (M.obj x) =
      eqToHom (by simp; rfl) := by
  have h := M.baseChange_id x
  -- `erw`: `extendScalarsId'` is stated for `(𝟙 A).hom`, which is `RingHom.id A` only up to
  -- unfolding.
  erw [ModuleCat.extendScalarsId'_hom_app] at h
  refine (Iso.inv_comp_eq _).2 ?_
  rw [h]
  simp
  rfl

/-- The cocycle condition of a module, in terms of the inverses of the base change isomorphisms
and Mathlib's compositor `ModuleCat.extendScalarsComp`. -/
lemma baseChange_inv_comp_extendScalarsComp (M : Module F) {A B C : CommAlgCat.{u} R}
    (φ : A ⟶ B) (ψ : B ⟶ C) (x : F.obj (op (op A))) :
    (M.baseChange (φ ≫ ψ) x).inv ≫
      (ModuleCat.extendScalarsComp (φ.hom : A →+* B) (ψ.hom : B →+* C)).hom.app (M.obj x) =
      eqToHom (by simp) ≫ (M.baseChange ψ (F.map φ.op.op x)).inv ≫
        (ModuleCat.extendScalars (ψ.hom : B →+* C)).map (M.baseChange φ x).inv := by
  have h := M.baseChange_comp φ ψ x
  -- `erw`: `extendScalarsComp'` is stated for `(φ ≫ ψ).hom`, which is the composite of the ring
  -- maps only up to unfolding.
  erw [ModuleCat.extendScalarsComp'_hom_app] at h
  refine (Iso.inv_comp_eq _).2 ?_
  rw [h]
  simp
  rfl

/-- The component at `X` of the strong transformation of a module `M`: the functor on the
discrete category of points of `F` at `X` sending `x` to `M_x`. -/
noncomputable def strongTransApp (M : Module F) (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    (discretePseudofunctor F).obj X ⟶ (CommAlgCat.moduleFamily R).obj X :=
  (ULift.downFunctor ⋙ Discrete.functor (fun x ↦ M.obj x)).toCatHom

/-- The naturality isomorphisms of the strong transformation of a module `M`: the inverses of
the base change isomorphisms of `M`. -/
noncomputable def strongTransNaturality (M : Module F)
    {X Y : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y) :
    (discretePseudofunctor F).map f ≫ M.strongTransApp Y ≅
      M.strongTransApp X ≫ (CommAlgCat.moduleFamily R).map f :=
  Cat.Hom.isoMk (natIsoOfDiscrete fun x ↦ (M.baseChange f.as.unop.unop x).symm)

/-- The strong transformation from `discretePseudofunctor F` to the module pseudofunctor given by
a module over `F`; its naturality isomorphisms are the inverses of the base change
isomorphisms. -/
noncomputable def toStrongTrans (M : Module F) :
    discretePseudofunctor F ⟶ CommAlgCat.moduleFamily R where
  app := M.strongTransApp
  naturality := M.strongTransNaturality
  naturality_naturality :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete _ _ _ M.strongTransNaturality
  naturality_id X := by
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
      _ _ _ (fun x ↦ ?_)
    -- `erw`: the source of `M.strongTransApp X` is a `Cat` object, not syntactically the lifted
    -- discrete category of the lemma.
    erw [map_eq_eqToHom_of_discrete]
    exact M.baseChange_inv_comp_extendScalarsId x.down.as
  naturality_comp f g := by
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators
      _ _ _ _ _ (fun x ↦ ?_)
    -- `erw`: the source of `M.strongTransApp X` is a `Cat` object, not syntactically the lifted
    -- discrete category of the lemma.
    erw [map_eq_eqToHom_of_discrete]
    exact M.baseChange_inv_comp_extendScalarsComp f.as.unop.unop g.as.unop.unop x.down.as

/-- The module over `F` given by a strong transformation from `discretePseudofunctor F` to the
module pseudofunctor: its module at `x` is the value of the component functor at `x`, and its
base change isomorphisms are the inverses of the naturality isomorphisms. -/
noncomputable def ofStrongTrans (η : discretePseudofunctor F ⟶ CommAlgCat.moduleFamily R) :
    Module F where
  obj {A} x := (η.app ⟨op (op A)⟩).toFunctor.obj (discretePt x)
  baseChange {A B} φ x := ((Cat.Hom.toNatIso (η.naturality ⟨φ.op.op⟩)).app (discretePt x)).symm
  baseChange_id {A} x := by
    -- `erw`: the naturality isomorphisms are indexed by `⟨φ.op.op⟩`, which is a
    -- composite or identity of `LocallyDiscrete` only up to unfolding.
    erw [Iso.symm_hom, Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.naturality_id_inv_app, map_eq_eqToHom_of_discrete,
      ModuleCat.extendScalarsId'_hom_app]
    -- The remaining `eqToHom` is along an equality of definitionally equal modules.
    exact ((Category.assoc _ _ _).trans (Category.id_comp _)).symm
  baseChange_comp {A B C} φ ψ x := by
    have h := Pseudofunctor.StrongTrans.naturality_comp_inv_app η
      (⟨φ.op.op⟩ : (⟨op (op A)⟩ : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) ⟶ ⟨op (op B)⟩)
      (⟨ψ.op.op⟩ : (⟨op (op B)⟩ : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) ⟶ ⟨op (op C)⟩)
      (discretePt x)
    -- `erw`: the naturality isomorphisms are indexed by `⟨φ.op.op⟩`, which is a
    -- composite or identity of `LocallyDiscrete` only up to unfolding.
    erw [Iso.symm_hom, Iso.app_inv, Cat.Hom.toNatIso_inv, h,
      map_eq_eqToHom_of_discrete, ModuleCat.extendScalarsComp'_hom_app]
    -- The remaining `eqToHom` is along an equality of definitionally equal modules.
    simp only [Iso.symm_hom, Iso.app_inv, Cat.Hom.toNatIso_inv]
    exact (Category.id_comp _).symm

@[simp]
lemma toStrongTrans_app (M : Module F) (X : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    M.toStrongTrans.app X = M.strongTransApp X :=
  rfl

/-- The naturality isomorphisms of `M.toStrongTrans` are the inverses of the base change
isomorphisms of `M`. -/
lemma toStrongTrans_naturality_hom_app (M : Module F)
    {X Y : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y)
    (x : (discretePseudofunctor F).obj X) :
    (M.toStrongTrans.naturality f).hom.toNatTrans.app x =
      (M.baseChange f.as.unop.unop x.down.as).inv :=
  rfl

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
  ⟨{ app X := (natTransOfDiscrete fun x ↦ f.app x).toCatHom₂
     naturality g := Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ by
       rw [toStrongTrans_naturality_hom_app, toStrongTrans_naturality_hom_app]
       exact Hom.app_comp_baseChange_inv f g.as.unop.unop x.down.as }⟩

variable (F) in
/-- Modules over `F` as strong transformations from `discretePseudofunctor F` to the module
pseudofunctor. -/
@[simps]
noncomputable def toStrongTransFunctor :
    Module F ⥤ (discretePseudofunctor F ⟶ CommAlgCat.moduleFamily R) where
  obj := toStrongTrans
  map := toStrongTransMap

/-- The morphism of modules induced by a modification of strong transformations. -/
noncomputable def ofStrongTransMap {η θ : discretePseudofunctor F ⟶ CommAlgCat.moduleFamily R}
    (Γ : η ⟶ θ) : ofStrongTrans η ⟶ ofStrongTrans θ where
  app {A} x := (Γ.as.app ⟨op (op A)⟩).toNatTrans.app (discretePt x)
  naturality φ x := by
    have h := congrArg (fun t ↦ (η.naturality ⟨φ.op.op⟩).inv.toNatTrans.app (discretePt x) ≫ t ≫
      (θ.naturality ⟨φ.op.op⟩).inv.toNatTrans.app (discretePt x))
      (Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom Γ ⟨φ.op.op⟩ (discretePt x))
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Cat.Hom.inv_hom_id_toNatTrans_app_assoc] at h
    exact h.symm

variable (F) in
/-- The functor from strong transformations to modules over `F`. -/
@[simps]
noncomputable def ofStrongTransFunctor :
    (discretePseudofunctor F ⟶ CommAlgCat.moduleFamily R) ⥤ Module F where
  obj := ofStrongTrans
  map := ofStrongTransMap

variable (F) in
/-- The unit isomorphism: a module is recovered from its strong transformation. -/
@[simps! hom_app_app inv_app_app]
noncomputable def strongTransUnitIso :
    𝟭 (Module F) ≅ toStrongTransFunctor F ⋙ ofStrongTransFunctor F :=
  NatIso.ofComponents (fun M ↦ isoMk (fun _ ↦ Iso.refl _) (fun _ _ ↦ by
    -- `erw`: the objects of the two modules agree only up to unfolding.
    erw [CategoryTheory.Functor.map_id, Category.id_comp]))
    (fun f ↦ hom_ext fun x ↦ (Category.comp_id (f.app x)).trans (Category.id_comp (f.app x)).symm)

variable (F) in
/-- The counit isomorphism: a strong transformation is recovered from its module. -/
noncomputable def strongTransCounitIso :
    ofStrongTransFunctor F ⋙ toStrongTransFunctor F ≅
      𝟭 (discretePseudofunctor F ⟶ CommAlgCat.moduleFamily R) :=
  NatIso.ofComponents (fun η ↦ Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Cat.Hom.isoMk (natIsoOfDiscrete fun _ ↦ Iso.refl _))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ by
      -- `erw`: the objects of the two modules agree only up to unfolding.
      erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
      rfl)) (fun _ ↦ by ext; simp; rfl)

variable (F) in
/-- Modules over `F` are equivalent to strong transformations from `F`, viewed as a pseudofunctor
to discrete categories, to the module pseudofunctor. -/
noncomputable def moduleEquivStrongTrans :
    Module F ≌ (discretePseudofunctor F ⟶ CommAlgCat.moduleFamily R) :=
  .mk (toStrongTransFunctor F) (ofStrongTransFunctor F) (strongTransUnitIso F)
    (strongTransCounitIso F)

end Module

end FunctorOfPoints

end TauCeti
