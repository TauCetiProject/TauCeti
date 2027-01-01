/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# The pseudofunctor of quasi-coherent modules

Descent theory for schemes is phrased in terms of `Cat`-valued pseudofunctors on
`LocallyDiscrete Scheme.{u}ᵒᵖ`: Mathlib's `Pseudofunctor.IsPrestack` and `Pseudofunctor.IsStack`
express that morphisms and objects descend along the coverings of a Grothendieck topology on
schemes, such as `Scheme.fpqcTopology`. This file packages the categories of quasi-coherent
modules as such a pseudofunctor, so that fpqc descent of quasi-coherent modules can be stated
as `Descent.qcohPseudofunctor.IsStack Scheme.fpqcTopology`.

The pseudofunctor `T ↦ T.Modules` with pullback of modules, together with its coherence
isomorphisms, is the left-adjoint part of Mathlib's `Scheme.Modules.pseudofunctor` (which also
records pushforward). Quasi-coherence is stable under pullback, so it is a property of objects
closed under the functoriality in the sense of Mathlib's `Pseudofunctor.ObjectProperty`, and the
quasi-coherent modules form the corresponding full sub-pseudofunctor. Its value at `T` is
`QuasicoherentSheaf T`, its value on a morphism is `QuasicoherentSheaf.pullback`, and its
coherence isomorphisms are those of pullback of modules, so they agree with
`QuasicoherentSheaf.pullbackId` and `QuasicoherentSheaf.pullbackComp`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor`: `T ↦ T.Modules` with pullback.
* `TauCeti.AlgebraicGeometry.Descent.modulesPullHom`: the restriction `pullHom` of a morphism of
  pullbacks of modules, as a morphism of sheaves of modules. Along the common side of two
  commutative squares it is the pullback conjugated by the square comparisons
  (`pullbackComp_hom_app_comp_modulesPullHom_comp_pullbackComp_inv_app`), and likewise for
  quasi-coherent modules (`qcohPseudofunctor_mapComp_inv_comp_pullHom_comp_mapComp_hom_hom`).
* `TauCeti.AlgebraicGeometry.Descent.isQuasicoherent`: quasi-coherence, as a property of objects
  of `modulesPseudofunctor` closed under pullback and isomorphisms.
* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor`: `T ↦ QuasicoherentSheaf T` with pullback.
* `TauCeti.AlgebraicGeometry.Descent.qcohDescentDataHom`: the gluing morphisms `u^* E ⟶ v^* E` of a
  descent datum along `f` on underlying modules, for `u ≫ f = v ≫ f`, with
  `qcohDescentDataHom_self`, `qcohDescentDataHom_comp`,
  `pullbackComp_inv_app_comp_pullback_map_qcohDescentDataHom` (compatibility with pullback) and
  `qcohDescentDataHom_ofObj` (the descent datum of a pulled-back module).
* `TauCeti.AlgebraicGeometry.Descent.qcohDescentDataIsoOfHEq`: descent data with equal underlying
  modules and agreeing gluing morphisms on underlying modules are isomorphic; its components are
  computed by `qcohDescentDataIsoOfHEq_hom_hom_hom` and `qcohDescentDataIsoOfHEq_inv_hom_hom`.
* `TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_toDescentData_obj_hom` and
  `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_toDescentData_obj_hom`: a transition of
  canonical descent data is the commutative-square comparison of module pullbacks.
* `TauCeti.AlgebraicGeometry.Descent.qcohDescentDataIsoApp`: an isomorphism of descent data gives
  isomorphisms between the underlying modules of the components.
* `TauCeti.AlgebraicGeometry.Descent.qcohPullbackIsoOfToDescentDataIso`: if a quasi-coherent
  module `M` induces a descent datum `D`, the isomorphisms from its pullbacks to the components
  of `D`.
* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_not_isGroupoid`: on a nonempty scheme the
  category of quasi-coherent modules is not a groupoid (the zero endomorphism of the structure
  sheaf is not invertible), so `qcohPseudofunctor` is not a pseudofunctor to groupoids.

## References

* The Stacks Project, Lemma 17.10.4 (01BG): pullback of modules is a pseudofunctor.
* The Stacks Project, Section 35.5 (023T): descent of quasi-coherent modules.
-/

public section

open CategoryTheory Limits Opposite Bicategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

namespace Descent

/-- The pseudofunctor sending a scheme `T` to the category `T.Modules` of `𝒪_T`-modules and a
morphism to pullback of modules. It is the left-adjoint part of Mathlib's
`Scheme.Modules.pseudofunctor`. -/
-- Exposed so that the categories `modulesPseudofunctor.obj T` unfold to `T.Modules` for
-- consumers, as the objects and morphisms of descent data live in these categories.
@[expose] noncomputable def modulesPseudofunctor : SchPseudofunctor.{u} :=
  Scheme.Modules.pseudofunctor.comp Adj.forget₁

@[simp]
lemma modulesPseudofunctor_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    modulesPseudofunctor.obj T = Cat.of T.as.unop.Modules :=
  (rfl)

@[simp]
lemma modulesPseudofunctor_map_toFunctor {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (modulesPseudofunctor.map f).toFunctor = Scheme.Modules.pullback f.as.unop :=
  (rfl)

/-- The unit isomorphisms of `modulesPseudofunctor` are those of pullback of modules. -/
@[simp]
lemma modulesPseudofunctor_mapId_hom_toNatTrans (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (modulesPseudofunctor.mapId T).hom.toNatTrans = (Scheme.Modules.pullbackId T.as.unop).hom := by
  ext M
  -- The coherence isomorphisms of `Adj.forget₁` are identities, which `simp` cannot remove
  -- because their source and target are only definitionally those of `Adj.forget₁.map₂Iso _`.
  exact Category.comp_id _

@[simp]
lemma modulesPseudofunctor_mapId_inv_toNatTrans (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (modulesPseudofunctor.mapId T).inv.toNatTrans = (Scheme.Modules.pullbackId T.as.unop).inv := by
  ext M
  exact Category.id_comp _

/-- The composition isomorphisms of `modulesPseudofunctor` are those of pullback of modules. -/
@[simp]
lemma modulesPseudofunctor_mapComp_hom_toNatTrans {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') (g : T' ⟶ T'') :
    (modulesPseudofunctor.mapComp f g).hom.toNatTrans =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv := by
  ext M
  exact Category.comp_id _

@[simp]
lemma modulesPseudofunctor_mapComp_inv_toNatTrans {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') (g : T' ⟶ T'') :
    (modulesPseudofunctor.mapComp f g).inv.toNatTrans =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).hom := by
  ext M
  exact Category.id_comp _

/-- The factorization form of module pullback composition, on the hom component. -/
lemma modulesPseudofunctor_mapComp'_hom_toNatTrans_app {A B C : Scheme.{u}} (a : B ⟶ C) (b : A ⟶ B)
    (c : A ⟶ C) (h : b ≫ a = c) (M : C.Modules) :
    (modulesPseudofunctor.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
      (by rw [← h]; rfl)).hom.toNatTrans.app M =
      (Scheme.Modules.pullbackCongr h).inv.app M ≫
        (Scheme.Modules.pullbackComp b a).inv.app M := by
  subst h
  simp only [op_comp, Quiver.Hom.comp_toLoc, Cat.Hom.comp_toFunctor,
    Pseudofunctor.mapComp'_eq_mapComp, modulesPseudofunctor_mapComp_hom_toNatTrans,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv]
  exact (Category.id_comp _).symm

/-- The factorization form of module pullback composition, on the inverse component. -/
lemma modulesPseudofunctor_mapComp'_inv_toNatTrans_app {A B C : Scheme.{u}} (a : B ⟶ C) (b : A ⟶ B)
    (c : A ⟶ C) (h : b ≫ a = c) (M : C.Modules) :
    (modulesPseudofunctor.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
      (by rw [← h]; rfl)).inv.toNatTrans.app M =
      (Scheme.Modules.pullbackComp b a).hom.app M ≫
        (Scheme.Modules.pullbackCongr h).hom.app M := by
  subst h
  simp only [op_comp, Quiver.Hom.comp_toLoc, Cat.Hom.comp_toFunctor,
    Pseudofunctor.mapComp'_eq_mapComp, modulesPseudofunctor_mapComp_inv_toNatTrans,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom]
  exact (Category.comp_id _).symm

/-- The pullback `pullHom φ g gf₁ gf₂` of a morphism `φ : f₁^* M₁ ⟶ f₂^* M₂` of modules along `g`,
the restriction map of Mathlib's presheaves of morphisms `Pseudofunctor.presheafHom`, is `g^* φ`
read through the composition isomorphisms of pullback and the identifications
`(g ≫ fᵢ)^* ≅ gfᵢ^*`. -/
lemma modulesPseudofunctor_pullHom {X₁ X₂ Y Y' : Scheme.{u}} {M₁ : X₁.Modules} {M₂ : X₂.Modules}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulesPseudofunctor) φ g gf₁ gf₂ hgf₁
        hgf₂ =
      (Scheme.Modules.pullbackCongr hgf₁).inv.app M₁ ≫
        (Scheme.Modules.pullbackComp g f₁).inv.app M₁ ≫ (Scheme.Modules.pullback g).map φ ≫
          (Scheme.Modules.pullbackComp g f₂).hom.app M₂ ≫
            (Scheme.Modules.pullbackCongr hgf₂).hom.app M₂ := by
  subst hgf₁ hgf₂
  simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Pseudofunctor.mapComp'_eq_mapComp,
    Scheme.Modules.pullbackCongr]
  -- The remaining sides agree up to the identification of `modulesPseudofunctor.map` with
  -- `Scheme.Modules.pullback` (`modulesPseudofunctor_map_toFunctor`), which holds by definition.
  rfl

/-- The restriction `pullHom φ g gf₁ gf₂` of a morphism `φ : f₁^* M₁ ⟶ f₂^* M₂` along `g`, typed
as a morphism `gf₁^* M₁ ⟶ gf₂^* M₂` of sheaves of modules on `Y'` rather than as a morphism in the
categories of `modulesPseudofunctor`. Its values on sections (`Scheme.Modules.Hom.app`) are then
sections of pullbacks of modules, which is the form in which restrictions are applied to
sections. -/
noncomputable def modulesPullHom {X₁ X₂ Y Y' : Scheme.{u}} {M₁ : X₁.Modules}
    {M₂ : X₂.Modules} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (Scheme.Modules.pullback gf₁).obj M₁ ⟶ (Scheme.Modules.pullback gf₂).obj M₂ :=
  Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulesPseudofunctor) φ g gf₁ gf₂ hgf₁ hgf₂

/-- `modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂` is the restriction `pullHom φ g gf₁ gf₂ hgf₁ hgf₂`
computed in the categories of `modulesPseudofunctor`. -/
lemma modulesPullHom_eq_pullHom {X₁ X₂ Y Y' : Scheme.{u}} {M₁ : X₁.Modules}
    {M₂ : X₂.Modules} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂ =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulesPseudofunctor) φ g gf₁ gf₂ hgf₁
        hgf₂ :=
  (rfl)

/-- Let `k ≫ f₁ = a ≫ g₁` and `k ≫ f₂ = b ≫ g₂`. The restriction along `k` of a morphism
`φ : f₁^* M ⟶ f₂^* N` of modules, read from `a^* g₁^* M` to `b^* g₂^* N` through the composition
isomorphisms of pullback, is `k^* φ` conjugated by the comparisons of the two squares. -/
lemma pullbackComp_hom_app_comp_modulesPullHom_comp_pullbackComp_inv_app
    {X₁ X₂ Y₁ Y₂ P Q : Scheme.{u}} {f₁ : P ⟶ X₁} {f₂ : P ⟶ X₂} {g₁ : Y₁ ⟶ X₁} {g₂ : Y₂ ⟶ X₂}
    {k : Q ⟶ P} {a : Q ⟶ Y₁} {b : Q ⟶ Y₂} (ha : k ≫ f₁ = a ≫ g₁) (hb : k ≫ f₂ = b ≫ g₂)
    {M : X₁.Modules} {N : X₂.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj M ⟶ (Scheme.Modules.pullback f₂).obj N) :
    (Scheme.Modules.pullbackComp a g₁).hom.app M ≫
        modulesPullHom φ k (a ≫ g₁) (b ≫ g₂) ha hb ≫
          (Scheme.Modules.pullbackComp b g₂).inv.app N =
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨ha⟩).inv.app M ≫
        (Scheme.Modules.pullback k).map φ ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hb⟩).hom.app N := by
  rw [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom]
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_inv_app,
    Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]

/-- Quasi-coherence of modules, as a property of the objects of `modulesPseudofunctor`. -/
-- Exposed so that `isQuasicoherent.prop T M` unfolds to `M.IsQuasicoherent` for consumers.
@[expose] def isQuasicoherent : modulesPseudofunctor.{u}.ObjectProperty where
  prop T := SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf

@[simp]
lemma isQuasicoherent_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : T.as.unop.Modules) :
    isQuasicoherent.prop T M ↔ M.IsQuasicoherent :=
  Iff.rfl

/-- Quasi-coherence is stable under pullback. -/
instance : isQuasicoherent.{u}.IsClosedUnderMapObj where
  map_obj {_ _} M hM f := by
    have : M.IsQuasicoherent := (isQuasicoherent_prop_iff _ M).1 hM
    exact Scheme.Modules.isQuasicoherent_pullback f.as.unop M

instance : isQuasicoherent.{u}.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    inferInstanceAs
      (SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf).IsClosedUnderIsomorphisms

/-- The pseudofunctor sending a scheme `T` to the category `QuasicoherentSheaf T` of
quasi-coherent `𝒪_T`-modules and a morphism to pullback of quasi-coherent modules
(`QuasicoherentSheaf.pullback`, see `qcohPseudofunctor_map_toFunctor`). It is the full
sub-pseudofunctor of `modulesPseudofunctor` on the quasi-coherent modules; Mathlib's
`Pseudofunctor.ObjectProperty.ι isQuasicoherent` is the inclusion. -/
-- Exposed so that the categories `qcohPseudofunctor.obj T` unfold to `QuasicoherentSheaf T` for
-- consumers, as the objects and morphisms of descent data live in these categories.
@[expose] noncomputable def qcohPseudofunctor : SchPseudofunctor.{u} :=
  isQuasicoherent.fullsubcategory

@[simp]
lemma qcohPseudofunctor_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    qcohPseudofunctor.obj T = Cat.of (QuasicoherentSheaf T.as.unop) :=
  (rfl)

/-- The underlying module of the pullback of a quasi-coherent module along `f` is its pullback
as a module. -/
@[simp]
lemma qcohPseudofunctor_map_toFunctor_obj_obj {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') (E : QuasicoherentSheaf T.as.unop) :
    ((qcohPseudofunctor.map f).toFunctor.obj E).obj =
      (Scheme.Modules.pullback f.as.unop).obj E.obj :=
  (rfl)

@[simp]
lemma qcohPseudofunctor_map_toFunctor_map_hom {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') {E F : QuasicoherentSheaf T.as.unop} (φ : E ⟶ F) :
    ((qcohPseudofunctor.map f).toFunctor.map φ).hom =
      (Scheme.Modules.pullback f.as.unop).map φ.hom :=
  (rfl)

/-- The functors of `qcohPseudofunctor` are the pullback functors of quasi-coherent modules. -/
lemma qcohPseudofunctor_map_toFunctor {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (qcohPseudofunctor.map f).toFunctor = QuasicoherentSheaf.pullback f.as.unop :=
  (QuasicoherentSheaf.pullback_def f.as.unop).symm

/-- The fibres of the pseudofunctor of quasi-coherent modules are preadditive. -/
noncomputable instance (T : LocallyDiscrete Scheme.{u}ᵒᵖ) : Preadditive (qcohPseudofunctor.obj T) :=
  inferInstanceAs (Preadditive (QuasicoherentSheaf T.as.unop))

/-- The transition functors of the pseudofunctor of quasi-coherent modules are additive. -/
instance {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (qcohPseudofunctor.map f).toFunctor.Additive := by
  rw [qcohPseudofunctor_map_toFunctor]
  exact QuasicoherentSheaf.pullback_additive _

/-- The unit isomorphisms of `qcohPseudofunctor` are those of pullback of modules. -/
@[simp]
lemma qcohPseudofunctor_mapId_hom_toNatTrans_app_hom (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (E : QuasicoherentSheaf T.as.unop) :
    ((qcohPseudofunctor.mapId T).hom.toNatTrans.app E).hom =
      (Scheme.Modules.pullbackId T.as.unop).hom.app E.obj :=
  NatTrans.congr_app (modulesPseudofunctor_mapId_hom_toNatTrans T) E.obj

@[simp]
lemma qcohPseudofunctor_mapId_inv_toNatTrans_app_hom (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (E : QuasicoherentSheaf T.as.unop) :
    ((qcohPseudofunctor.mapId T).inv.toNatTrans.app E).hom =
      (Scheme.Modules.pullbackId T.as.unop).inv.app E.obj :=
  NatTrans.congr_app (modulesPseudofunctor_mapId_inv_toNatTrans T) E.obj

/-- The composition isomorphisms of `qcohPseudofunctor` are those of pullback of modules. -/
@[simp]
lemma qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') (g : T' ⟶ T'') (E : QuasicoherentSheaf T.as.unop) :
    ((qcohPseudofunctor.mapComp f g).hom.toNatTrans.app E).hom =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app E.obj :=
  NatTrans.congr_app (modulesPseudofunctor_mapComp_hom_toNatTrans f g) E.obj

@[simp]
lemma qcohPseudofunctor_mapComp_inv_toNatTrans_app_hom {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') (g : T' ⟶ T'') (E : QuasicoherentSheaf T.as.unop) :
    ((qcohPseudofunctor.mapComp f g).inv.toNatTrans.app E).hom =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).hom.app E.obj :=
  NatTrans.congr_app (modulesPseudofunctor_mapComp_inv_toNatTrans f g) E.obj

/-- The composition isomorphisms `qcohPseudofunctor.mapComp'` along a factorization `b ≫ a = c`,
used by descent data, are those of pullback of modules, read through `c^* ≅ (b ≫ a)^*`. -/
@[simp]
lemma qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom {X Y Z : Scheme.{u}} (a : Y ⟶ Z)
    (b : X ⟶ Y) (c : X ⟶ Z) (h : b ≫ a = c) (E : QuasicoherentSheaf Z) :
    ((qcohPseudofunctor.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app E).hom =
      ((Scheme.Modules.pullbackCongr h).inv.app E.obj ≫
        (Scheme.Modules.pullbackComp b a).inv.app E.obj : (Scheme.Modules.pullback c).obj E.obj ⟶
          (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback a).obj E.obj)) := by
  subst h
  simp only [op_comp, Quiver.Hom.comp_toLoc, Cat.Hom.comp_toFunctor,
    Pseudofunctor.mapComp'_eq_mapComp, qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv]
  -- The identity is formed in `SheafOfModules` rather than in `Scheme.Modules`, so `simp` does not
  -- remove it.
  exact (Category.id_comp _).symm

@[simp]
lemma qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom {X Y Z : Scheme.{u}} (a : Y ⟶ Z)
    (b : X ⟶ Y) (c : X ⟶ Z) (h : b ≫ a = c) (E : QuasicoherentSheaf Z) :
    ((qcohPseudofunctor.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app E).hom =
      ((Scheme.Modules.pullbackComp b a).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr h).hom.app E.obj :
          (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback a).obj E.obj) ⟶
            (Scheme.Modules.pullback c).obj E.obj) := by
  subst h
  simp only [op_comp, Quiver.Hom.comp_toLoc, Cat.Hom.comp_toFunctor,
    Pseudofunctor.mapComp'_eq_mapComp, qcohPseudofunctor_mapComp_inv_toNatTrans_app_hom,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom]
  -- As above, the identity is formed in `SheafOfModules`.
  exact (Category.comp_id _).symm

/-- The pullback `pullHom φ g gf₁ gf₂` of a morphism of quasi-coherent modules, the restriction
map of Mathlib's presheaves of morphisms `Pseudofunctor.presheafHom` for `qcohPseudofunctor`, is
the pullback of the underlying morphism of modules for `modulesPseudofunctor`. -/
lemma qcohPseudofunctor_pullHom_hom {X₁ X₂ Y Y' : Scheme.{u}}
    {M₁ : qcohPseudofunctor.obj (.mk (op X₁))} {M₂ : qcohPseudofunctor.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ g gf₁ gf₂ hgf₁ hgf₂).hom =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulesPseudofunctor)
        (M₁ := (M₁ : QuasicoherentSheaf X₁).obj) (M₂ := (M₂ : QuasicoherentSheaf X₂).obj) φ.hom g
        gf₁ gf₂ hgf₁ hgf₂ := by
  subst hgf₁ hgf₂
  -- The coherence isomorphisms of `qcohPseudofunctor` are those of `modulesPseudofunctor` on
  -- underlying modules by definition (`Pseudofunctor.ObjectProperty.mapComp_hom_app`).
  rfl

/-- Pulling back a morphism of quasi-coherent modules acts on the underlying module map
with the two pullback composition comparisons. -/
theorem qcohPseudofunctor_pullHom_hom_eq {A B V W : Scheme.{u}}
    {L : qcohPseudofunctor.obj (.mk (op A))} {M : qcohPseudofunctor.obj (.mk (op B))}
    {a : V ⟶ A} {b : V ⟶ B}
    (e : (qcohPseudofunctor.map a.op.toLoc).toFunctor.obj L ⟶
      (qcohPseudofunctor.map b.op.toLoc).toFunctor.obj M)
    (r : W ⟶ V) (ra : W ⟶ A) (rb : W ⟶ B) (ha : r ≫ a = ra) (hb : r ≫ b = rb) :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom e r ra rb ha hb).hom =
      (Scheme.Modules.pullbackCongr ha).inv.app L.obj ≫
      (Scheme.Modules.pullbackComp r a).inv.app L.obj ≫
      (Scheme.Modules.pullback r).map e.hom ≫
      (Scheme.Modules.pullbackComp r b).hom.app M.obj ≫
      (Scheme.Modules.pullbackCongr hb).hom.app M.obj :=
  (qcohPseudofunctor_pullHom_hom e r ra rb ha hb).trans
    (modulesPseudofunctor_pullHom e.hom r ra rb ha hb)

/-- The module map underlying a composite of three morphisms in a fibre of `qcohPseudofunctor` is
the composite in the category of modules. -/
private lemma qcohPseudofunctor_comp_comp_hom {T : Scheme.{u}}
    {K L M N : qcohPseudofunctor.obj (.mk (op T))} (p : K ⟶ L) (q : L ⟶ M) (r : M ⟶ N) :
    (p ≫ q ≫ r).hom = CategoryStruct.comp (obj := T.Modules) p.hom
      (CategoryStruct.comp (obj := T.Modules) q.hom r.hom) :=
  -- The fibres are induced categories, with composition of modules by definition.
  rfl

/-- Let `k ≫ f₁ = a ≫ g₁` and `k ≫ f₂ = b ≫ g₂`. The restriction along `k` of a morphism
`φ : f₁^* M ⟶ f₂^* N` of quasi-coherent modules, read from `a^* g₁^* M` to `b^* g₂^* N`, is on
underlying modules `k^* φ` conjugated by the comparisons of the two squares. -/
lemma qcohPseudofunctor_mapComp_inv_comp_pullHom_comp_mapComp_hom_hom
    {X₁ X₂ Y₁ Y₂ P Q : Scheme.{u}} {f₁ : P ⟶ X₁} {f₂ : P ⟶ X₂} {g₁ : Y₁ ⟶ X₁} {g₂ : Y₂ ⟶ X₂}
    {k : Q ⟶ P} {a : Q ⟶ Y₁} {b : Q ⟶ Y₂} (ha : k ≫ f₁ = a ≫ g₁) (hb : k ≫ f₂ = b ≫ g₂)
    {M : qcohPseudofunctor.obj (.mk (op X₁))} {N : qcohPseudofunctor.obj (.mk (op X₂))}
    (φ : (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj M ⟶
      (qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj N) :
    ((qcohPseudofunctor.mapComp g₁.op.toLoc a.op.toLoc).inv.toNatTrans.app M ≫
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ k (a ≫ g₁) (b ≫ g₂) ha hb ≫
          (qcohPseudofunctor.mapComp g₂.op.toLoc b.op.toLoc).hom.toNatTrans.app N).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨ha⟩).inv.app M.obj ≫
        (Scheme.Modules.pullback k).map φ.hom ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hb⟩).hom.app N.obj := by
  -- The fibres of `qcohPseudofunctor` are categories of quasi-coherent modules by definition, but
  -- `rw` does not see this. It finds the formula for the composite only if the three factors are
  -- given, and the formulas for the outer factors only if `M` and `N` are given. So we split the
  -- composite with `trans`, turn to the formula for modules, and compare the three factors by
  -- `congrArg₂` for composition in `Q.Modules`.
  refine (qcohPseudofunctor_comp_comp_hom _ _ _).trans (Eq.trans ?_
    (pullbackComp_hom_app_comp_modulesPullHom_comp_pullbackComp_inv_app ha hb φ.hom))
  exact congrArg₂ (CategoryStruct.comp (obj := Q.Modules))
    (qcohPseudofunctor_mapComp_inv_toNatTrans_app_hom g₁.op.toLoc a.op.toLoc M)
    (congrArg₂ (CategoryStruct.comp (obj := Q.Modules))
      ((qcohPseudofunctor_pullHom_hom φ k _ _ ha hb).trans
        (modulesPullHom_eq_pullHom _ _ _ _ _ _).symm)
      (qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom g₂.op.toLoc b.op.toLoc N))

/-- On a nonempty scheme the quasi-coherent modules do not form a groupoid: the zero
endomorphism of the structure sheaf is not an isomorphism, since `Γ(T, ⊤)` is a nonzero ring.
So `qcohPseudofunctor` is not a pseudofunctor to groupoids, and its descent is not that of a
stack in groupoids. (On the empty scheme every module is zero, and the category is a groupoid.) -/
theorem qcohPseudofunctor_not_isGroupoid (T : Scheme.{u}) [Nonempty T] :
    ¬ IsGroupoid (qcohPseudofunctor.obj ⟨op T⟩) := by
  intro h
  let O : QuasicoherentSheaf T := ⟨SheafOfModules.unit T.ringCatSheaf, inferInstance⟩
  have h₀ : IsIso (ObjectProperty.homMk (P := SheafOfModules.isQuasicoherent T.ringCatSheaf)
      (0 : O.obj ⟶ O.obj)) := IsGroupoid.all_isIso (C := qcohPseudofunctor.obj ⟨op T⟩) _
  have h₁ : IsIso (0 : O.obj ⟶ O.obj) := by
    simpa only [ObjectProperty.ι_map, ObjectProperty.homMk_hom] using
      (ObjectProperty.ι (SheafOfModules.isQuasicoherent T.ringCatSheaf)).map_isIso
        (ObjectProperty.homMk (0 : O.obj ⟶ O.obj))
  -- If `0 : 𝒪_T ⟶ 𝒪_T` is invertible, then `𝟙 = 0`, so `1 = 0` in the ring `Γ(T, ⊤)`.
  have h₂ := congr($((isIsoZeroSelfEquiv O.obj) h₁).val.app (op ⊤) (1 : Γ(T, ⊤)))
  have : Nonempty (⊤ : T.Opens) := ⟨⟨Classical.arbitrary T, trivial⟩⟩
  -- The zero morphism of sheaves of modules is the zero morphism of the underlying presheaves.
  have h₃ : (0 : O.obj ⟶ O.obj).val = 0 := rfl
  simp only [SheafOfModules.id_val, h₃, PresheafOfModules.zero_app] at h₂
  exact one_ne_zero (α := Γ(T, ⊤)) h₂

open Scheme.Modules in
/-- The transition of the canonical descent datum of a module `M` along a family `f`, over an object
with maps `a` and `b` to two members of the family, is the comparison `a^* f_i^* M ≅ b^* f_j^* M`
of the two composite pullbacks. -/
lemma modulesPseudofunctor_toDescentData_obj_hom {ι : Type*} {S Y : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) {i j : ι} {a : Y ⟶ X i} {b : Y ⟶ X j} (q : Y ⟶ S)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (M : S.Modules) :
    ((modulesPseudofunctor.toDescentData f).obj M).hom q a b ha hb =
      (pullbackCompIsoOfCommSq ⟨ha.trans hb.symm⟩).hom.app M := by
  subst ha
  refine (congrArg₂ (· ≫ ·) (modulesPseudofunctor_mapComp'_inv_toNatTrans_app (f i) a _ rfl M)
    (modulesPseudofunctor_mapComp'_hom_toNatTrans_app (f j) b _ hb M)).trans ?_
  rw [pullbackCompIsoOfCommSq_hom_app]
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    eqToIso.inv, eqToIso.hom]
  -- The sides differ only in the instance composing them: that of the categories of
  -- `modulesPseudofunctor`, which is by definition that of `Y.Modules`.
  rfl

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat in
/-- The underlying canonical descent map is the composite of pullback comparisons. -/
theorem qcohPseudofunctor_ofObj_hom_hom {Z : Scheme.{u}} {ι : Type v} {Y : ι → Scheme.{u}}
    (d : ∀ i, Y i ⟶ Z) (M : QuasicoherentSheaf Z) {V : Scheme.{u}}
    (q : V ⟶ Z) {i j : ι} (a : V ⟶ Y i) (b : V ⟶ Y j)
    (ha : a ≫ d i = q) (hb : b ≫ d j = q) :
    ((DescentData.ofObj (F := qcohPseudofunctor) (f := d) M).hom q a b ha hb).hom =
      ((Scheme.Modules.pullbackComp a (d i)).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr ha).hom.app M.obj) ≫
      ((Scheme.Modules.pullbackCongr hb).inv.app M.obj ≫
        (Scheme.Modules.pullbackComp b (d j)).inv.app M.obj) := by
  have h := congrArg InducedCategory.Hom.hom
    (DescentData.ofObj_hom (F := qcohPseudofunctor) (f := d) M V q i j a b ha hb)
  have hL := qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom (d i) a q ha M
  have hR := qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom (d j) b q hb M
  exact h.trans ((InducedCategory.comp_hom _ _).trans (congrArg₂ (· ≫ ·) hL hR))

open Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat in
/-- On any overlap square, the transition of the canonical quasi-coherent descent datum is the
comparison of the two composite module pullbacks. -/
lemma qcohPseudofunctor_toDescentData_obj_hom {ι : Type*} {S Y : Scheme.{u}} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) {i j : ι} {a : Y ⟶ X i} {b : Y ⟶ X j}
    (sq : CommSq a b (f i) (f j)) (M : QuasicoherentSheaf S) :
    (((qcohPseudofunctor.toDescentData f).obj M).hom
      (a ≫ f i) a b rfl sq.w.symm).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app M.obj :=
  -- The morphism underlying a transition of `qcohPseudofunctor` is by definition the transition of
  -- `modulesPseudofunctor` for the underlying module.
  modulesPseudofunctor_toDescentData_obj_hom f _ rfl sq.w.symm M.obj

/-- For morphisms `σ : L ⟶ L'` and `τ : M ⟶ M'` of quasi-coherent modules, and `d : f^* L ⟶ g^* M`
and `e : f^* L' ⟶ g^* M'`, the square formed by the pullbacks `f^* σ` and `g^* τ` and by `d` and
`e` commutes precisely when the square of underlying modules commutes. -/
lemma qcohPseudofunctor_map_comp_eq_comp_map_iff {A B T : LocallyDiscrete Scheme.{u}ᵒᵖ} {f : A ⟶ T}
    {g : B ⟶ T} {L L' : QuasicoherentSheaf A.as.unop} {M M' : QuasicoherentSheaf B.as.unop}
    (σ : L ⟶ L') (τ : M ⟶ M')
    (d : (qcohPseudofunctor.map f).toFunctor.obj L ⟶ (qcohPseudofunctor.map g).toFunctor.obj M)
    (e : (qcohPseudofunctor.map f).toFunctor.obj L' ⟶ (qcohPseudofunctor.map g).toFunctor.obj M') :
    (qcohPseudofunctor.map f).toFunctor.map σ ≫ e = d ≫ (qcohPseudofunctor.map g).toFunctor.map τ ↔
      (Scheme.Modules.pullback f.as.unop).map σ.hom ≫ e.hom =
        d.hom ≫ (Scheme.Modules.pullback g.as.unop).map τ.hom :=
  let I := ObjectProperty.ι (SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf)
  (I.map_injective_iff _ _).symm.trans (Eq.congr
    ((I.map_comp _ e).trans (congrArg (· ≫ e.hom) (qcohPseudofunctor_map_toFunctor_map_hom f σ)))
    ((I.map_comp d _).trans (congrArg (d.hom ≫ ·) (qcohPseudofunctor_map_toFunctor_map_hom g τ))))

open Pseudofunctor.LocallyDiscreteOpToCat in
/-- For morphisms from the components of the canonical descent datum, the overlap square
commutes precisely when the underlying module square with the comparison of composite
pullbacks commutes. -/
lemma qcohPseudofunctor_toDescentData_obj_hom_comp_iff {ι : Type*} {S Y : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) {i j : ι}
    {a : Y ⟶ X i} {b : Y ⟶ X j} (sq : CommSq a b (f i) (f j))
    (P : QuasicoherentSheaf S) {L : QuasicoherentSheaf (X i)}
    {M : QuasicoherentSheaf (X j)}
    (σ : ((qcohPseudofunctor.toDescentData f).obj P).obj i ⟶ L)
    (τ : ((qcohPseudofunctor.toDescentData f).obj P).obj j ⟶ M)
    (e : (qcohPseudofunctor.map a.op.toLoc).toFunctor.obj L ⟶
      (qcohPseudofunctor.map b.op.toLoc).toFunctor.obj M) :
    (qcohPseudofunctor.map a.op.toLoc).toFunctor.map σ ≫ e =
      ((qcohPseudofunctor.toDescentData f).obj P).hom (a ≫ f i) a b rfl sq.w.symm ≫
        (qcohPseudofunctor.map b.op.toLoc).toFunctor.map τ ↔
    (Scheme.Modules.pullback a).map σ.hom ≫ e.hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app P.obj ≫
        (Scheme.Modules.pullback b).map τ.hom := by
  rw [← qcohPseudofunctor_toDescentData_obj_hom f sq P]
  exact qcohPseudofunctor_map_comp_eq_comp_map_iff σ τ _ e

section DescentDataHom

variable {X S : Scheme.{u}} (f : X ⟶ S)
  (D : qcohPseudofunctor.DescentData (fun _ : PUnit ↦ f))

/-- The gluing morphism `u^* E ⟶ v^* E` of a descent datum `D` along `f` on underlying modules,
for `u v : Y ⟶ X` with `u ≫ f = v ≫ f`, where `E` is the module of `D`. -/
def qcohDescentDataHom {Y : Scheme.{u}} (u v : Y ⟶ X) (h : u ≫ f = v ≫ f) :
    (Scheme.Modules.pullback u).obj (D.obj PUnit.unit).obj ⟶
      (Scheme.Modules.pullback v).obj (D.obj PUnit.unit).obj :=
  (D.hom (u ≫ f) u v rfl h.symm).hom

variable {f D}

/-- The gluing morphism from `u^* E` to itself is the identity. -/
@[simp]
lemma qcohDescentDataHom_self {Y : Scheme.{u}} (u : Y ⟶ X) :
    qcohDescentDataHom f D u u rfl = 𝟙 _ := by
  rw [qcohDescentDataHom, D.hom_self _ _ rfl]
  rfl

/-- `qcohDescentDataHom` is the underlying morphism of modules of `D.hom q u v` for any `q` through
which both `u ≫ f` and `v ≫ f` factor. -/
lemma qcohDescentDataHom_eq {Y : Scheme.{u}} (q : Y ⟶ S) (u v : Y ⟶ X) (hu : u ≫ f = q)
    (hv : v ≫ f = q) :
    qcohDescentDataHom f D u v (hu.trans hv.symm) = (D.hom q u v hu hv).hom := by
  subst hu
  rfl

/-- The gluing morphisms compose: `δ(u, v) ≫ δ(v, w) = δ(u, w)`. -/
@[reassoc (attr := simp)]
lemma qcohDescentDataHom_comp {Y : Scheme.{u}} (u v w : Y ⟶ X) (h : u ≫ f = v ≫ f)
    (h' : v ≫ f = w ≫ f) :
    qcohDescentDataHom f D u v h ≫ qcohDescentDataHom f D v w h' =
      qcohDescentDataHom f D u w (h.trans h') := by
  rw [qcohDescentDataHom_eq (u ≫ f) v w h.symm (h.trans h').symm, qcohDescentDataHom,
    qcohDescentDataHom_eq (u ≫ f) u w rfl (h.trans h').symm, ← D.hom_comp (u ≫ f) u v w]
  rfl

/-- The gluing morphisms are compatible with pullback: `g^* δ(u, v)`, read through
`g^* u^* ≅ (g ≫ u)^*` and `g^* v^* ≅ (g ≫ v)^*`, is `δ(g ≫ u, g ≫ v)`. -/
lemma pullbackComp_inv_app_comp_pullback_map_qcohDescentDataHom {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (u v : Y ⟶ X) (h : u ≫ f = v ≫ f) :
    (Scheme.Modules.pullbackComp g u).inv.app _ ≫
        (Scheme.Modules.pullback g).map (qcohDescentDataHom f D u v h) ≫
          (Scheme.Modules.pullbackComp g v).hom.app _ =
      qcohDescentDataHom f D (g ≫ u) (g ≫ v) (by simp [h]) := by
  have H := (qcohPseudofunctor_pullHom_hom (D.hom (u ≫ f) u v rfl h.symm) g (g ≫ u) (g ≫ v) rfl
    rfl).symm.trans (congrArg InducedCategory.Hom.hom (D.pullHom_hom g (u ≫ f) (g ≫ u ≫ f) rfl
      (i₁ := PUnit.unit) (i₂ := PUnit.unit) u v rfl h.symm (g ≫ u) (g ≫ v) rfl rfl))
  have H' := (modulesPseudofunctor_pullHom (M₁ := (D.obj PUnit.unit).obj)
    (M₂ := (D.obj PUnit.unit).obj) (qcohDescentDataHom f D u v h) g (g ≫ u) (g ≫ v) rfl
    rfl).symm.trans H
  -- The identifications `(g ≫ u)^* = (g ≫ u)^*` of `pullHom` are identities.
  have e {Z : Scheme.{u}} (a : Z ⟶ X) :
      (Scheme.Modules.pullbackCongr (rfl : a = a)).hom.app (D.obj PUnit.unit).obj = 𝟙 _ ∧
        (Scheme.Modules.pullbackCongr (rfl : a = a)).inv.app (D.obj PUnit.unit).obj = 𝟙 _ :=
    ⟨rfl, rfl⟩
  rw [(e _).1, (e _).2, Category.id_comp, Category.comp_id] at H'
  rw [H', qcohDescentDataHom_eq (g ≫ u ≫ f) (g ≫ u) (g ≫ v) (by simp) (by simp [h])]

/-- The gluing morphisms of the descent datum of the pullback of a quasi-coherent module `M` on
`S` are the canonical identifications `u^* f^* M ≅ (u ≫ f)^* M = (v ≫ f)^* M ≅ v^* f^* M`. -/
lemma qcohDescentDataHom_ofObj (M : QuasicoherentSheaf S) {Y : Scheme.{u}} (u v : Y ⟶ X)
    (h : u ≫ f = v ≫ f) :
    qcohDescentDataHom f (.ofObj M) u v h =
      (Scheme.Modules.pullbackComp u f).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr h).hom.app M.obj ≫
          (Scheme.Modules.pullbackComp v f).inv.app M.obj := by
  have h₁ := qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom f u (u ≫ f) rfl M
  have h₂ := qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom f v (u ≫ f) h.symm M
  have e : (Scheme.Modules.pullbackCongr (rfl : u ≫ f = u ≫ f)).hom.app M.obj = 𝟙 _ := rfl
  rw [e, Category.comp_id] at h₁
  -- `(v ≫ f)^* ≅ (u ≫ f)^*` read backwards is `(u ≫ f)^* ≅ (v ≫ f)^*`: both are `eqToHom`.
  exact (congrArg₂ (· ≫ ·) h₁ h₂).trans (Category.assoc _ _ _)

end DescentDataHom

/-- **Isomorphisms of quasi-coherent descent data with equal underlying modules.** Two descent data
`D₁` and `D₂` along a family `d` whose underlying sheaves of modules are equal, and whose gluing
morphisms agree on underlying sheaves of modules (up to these equalities), are isomorphic; the
components of the isomorphism are the identifications `eqToIso` of the underlying modules. This
compares descent data that are equal only up to unfolding, without checking that equality on the
quasi-coherent sheaves. -/
noncomputable def qcohDescentDataIsoOfHEq {ι : Type*} {Z : Scheme.{u}} {Y : ι → Scheme.{u}}
    {d : ∀ i, Y i ⟶ Z} {D₁ D₂ : qcohPseudofunctor.DescentData d}
    (hobj : ∀ i, (D₁.obj i).obj = (D₂.obj i).obj)
    (comm : ∀ ⦃W : Scheme.{u}⦄ (r : W ⟶ Z) ⦃i₁ i₂ : ι⦄ (f₁ : W ⟶ Y i₁) (f₂ : W ⟶ Y i₂)
      (hf₁ : f₁ ≫ d i₁ = r) (hf₂ : f₂ ≫ d i₂ = r),
      (D₁.hom r f₁ f₂ hf₁ hf₂).hom ≍ (D₂.hom r f₁ f₂ hf₁ hf₂).hom) :
    D₁ ≅ D₂ :=
  Pseudofunctor.DescentData.isoMk (fun i ↦ ObjectProperty.isoMk _ (eqToIso (hobj i)))
    fun _ r i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ ObjectProperty.hom_ext _ <|
      (ObjectProperty.FullSubcategory.comp_hom _
        ((qcohPseudofunctor.map f₁.op.toLoc).toFunctor.map
          (ObjectProperty.isoMk _ (eqToIso (hobj i₁))).hom)
        (D₂.hom r f₁ f₂ hf₁ hf₂)).trans <| Eq.trans (by
          -- On underlying modules the two components are pullbacks of `eqToHom`s, and the
          -- gluing morphisms agree after transport along the equalities of modules.
          have h {A B : (Y i₁).Modules} {A' B' : (Y i₂).Modules} (hA : A = B) (hA' : A' = B')
              {x : (Scheme.Modules.pullback f₁).obj A ⟶ (Scheme.Modules.pullback f₂).obj A'}
              {y : (Scheme.Modules.pullback f₁).obj B ⟶ (Scheme.Modules.pullback f₂).obj B'}
              (hxy : x ≍ y) :
              (Scheme.Modules.pullback f₁).map (eqToHom hA) ≫ y =
                x ≫ (Scheme.Modules.pullback f₂).map (eqToHom hA') := by
            subst hA hA'
            rw [eq_of_heq hxy, eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
          exact h (hobj i₁) (hobj i₂) (comm r f₁ f₂ hf₁ hf₂))
        (ObjectProperty.FullSubcategory.comp_hom _ (D₁.hom r f₁ f₂ hf₁ hf₂)
          ((qcohPseudofunctor.map f₂.op.toLoc).toFunctor.map
            (ObjectProperty.isoMk _ (eqToIso (hobj i₂))).hom)).symm

section qcohDescentDataIsoOfHEq

variable {ι : Type*} {Z : Scheme.{u}} {Y : ι → Scheme.{u}} {d : ∀ i, Y i ⟶ Z}
  {D₁ D₂ : qcohPseudofunctor.DescentData d} (hobj : ∀ i, (D₁.obj i).obj = (D₂.obj i).obj)
  (comm : ∀ ⦃W : Scheme.{u}⦄ (r : W ⟶ Z) ⦃i₁ i₂ : ι⦄ (f₁ : W ⟶ Y i₁) (f₂ : W ⟶ Y i₂)
    (hf₁ : f₁ ≫ d i₁ = r) (hf₂ : f₂ ≫ d i₂ = r),
    (D₁.hom r f₁ f₂ hf₁ hf₂).hom ≍ (D₂.hom r f₁ f₂ hf₁ hf₂).hom)

/-- The components of `qcohDescentDataIsoOfHEq` are, on underlying modules, the identifications
`eqToHom` of the underlying modules. -/
@[simp]
lemma qcohDescentDataIsoOfHEq_hom_hom_hom (i : ι) :
    ((qcohDescentDataIsoOfHEq hobj comm).hom.hom i).hom = eqToHom (hobj i) :=
  (rfl)

/-- The components of the inverse of `qcohDescentDataIsoOfHEq` are, on underlying modules, the
identifications `eqToHom` of the underlying modules. -/
@[simp]
lemma qcohDescentDataIsoOfHEq_inv_hom_hom (i : ι) :
    ((qcohDescentDataIsoOfHEq hobj comm).inv.hom i).hom = eqToHom (hobj i).symm :=
  (rfl)

end qcohDescentDataIsoOfHEq

end Descent

namespace QuasicoherentSheaf

open Descent

/-- `QuasicoherentSheaf.pullbackId` is the unit isomorphism of `qcohPseudofunctor`, up to the
identification `pullback_obj_obj` of the underlying modules. -/
theorem pullbackId_hom_app_hom_eq_qcohPseudofunctor (X : Scheme.{u}) (E : QuasicoherentSheaf X) :
    ((pullbackId X).hom.app E).hom =
      eqToHom (pullback_obj_obj (𝟙 X) E) ≫
        ((qcohPseudofunctor.mapId ⟨op X⟩).hom.toNatTrans.app E).hom := by
  rw [pullbackId_hom_app_hom, qcohPseudofunctor_mapId_hom_toNatTrans_app_hom]

theorem pullbackId_inv_app_hom_eq_qcohPseudofunctor (X : Scheme.{u}) (E : QuasicoherentSheaf X) :
    ((pullbackId X).inv.app E).hom =
      ((qcohPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app E).hom ≫
        eqToHom (pullback_obj_obj (𝟙 X) E).symm := by
  rw [pullbackId_inv_app_hom, qcohPseudofunctor_mapId_inv_toNatTrans_app_hom]
  -- The two sides now differ only in whether the composite is formed in `X.Modules` or in
  -- `SheafOfModules X.ringCatSheaf`, which are the same category by definition.
  rfl

/-- `QuasicoherentSheaf.pullbackComp` is the composition isomorphism of `qcohPseudofunctor`, up to
the identifications `pullback_obj_obj` and `pullbackComp_obj_obj` of the underlying modules. -/
theorem pullbackComp_hom_app_hom_eq_qcohPseudofunctor {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (E : QuasicoherentSheaf Z) :
    ((pullbackComp f g).hom.app E).hom =
      eqToHom (pullbackComp_obj_obj f g E) ≫
        ((qcohPseudofunctor.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app E).hom ≫
        eqToHom (pullback_obj_obj (f ≫ g) E).symm := by
  rw [pullbackComp_hom_app_hom, qcohPseudofunctor_mapComp_inv_toNatTrans_app_hom]
  -- As above, the composites differ only in being formed in `X.Modules` or in sheaves of modules.
  rfl

theorem pullbackComp_inv_app_hom_eq_qcohPseudofunctor {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (E : QuasicoherentSheaf Z) :
    ((pullbackComp f g).inv.app E).hom =
      eqToHom (pullback_obj_obj (f ≫ g) E) ≫
        ((qcohPseudofunctor.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app E).hom ≫
        eqToHom (pullbackComp_obj_obj f g E).symm := by
  rw [pullbackComp_inv_app_hom, qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom]
  rfl

end QuasicoherentSheaf


namespace Descent

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

/-- A component of the descent map is the ordinary pullback of the underlying module map. -/
lemma qcohPseudofunctor_toDescentData_map_hom_hom {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z) {M N : QuasicoherentSheaf Z}
    (φ : M ⟶ N) (i : ι) :
    (((qcohPseudofunctor.toDescentData d).map φ).hom i).hom =
      (Scheme.Modules.pullback (d i)).map φ.hom := by
  exact (congrArg InducedCategory.Hom.hom
    (Pseudofunctor.toDescentData_map_hom qcohPseudofunctor d φ i)).trans
      (qcohPseudofunctor_map_toFunctor_map_hom (d i).op.toLoc φ)

/-- A morphism of quasi-coherent descent data along a family `d` is determined by the morphisms of
sheaves of modules underlying its components. -/
lemma qcohDescentData_hom_ext {Z : Scheme.{u}} {ι : Type v} {Y : ι → Scheme.{u}}
    {d : ∀ i, Y i ⟶ Z} {A B : qcohPseudofunctor.DescentData d} {f g : A ⟶ B}
    (h : ∀ i, (f.hom i).hom = (g.hom i).hom) : f = g :=
  DescentData.hom_ext fun i ↦ ObjectProperty.hom_ext _ (h i)

/-- The components of a composite of morphisms of quasi-coherent descent data along a family `d`
are, on underlying modules, the composites of the components. -/
lemma qcohDescentData_comp_hom_hom {Z : Scheme.{u}} {ι : Type v} {Y : ι → Scheme.{u}}
    {d : ∀ i, Y i ⟶ Z} {A B C : qcohPseudofunctor.DescentData d} (f : A ⟶ B) (g : B ⟶ C) (i : ι) :
    ((f ≫ g).hom i).hom = (f.hom i).hom ≫ (g.hom i).hom :=
  (congrArg InducedCategory.Hom.hom (DescentData.comp_hom f g i)).trans
    (ObjectProperty.FullSubcategory.comp_hom _ _ _)

/-- An isomorphism of quasi-coherent descent data gives isomorphisms between the underlying
modules of the components. -/
noncomputable def qcohDescentDataIsoApp {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} {d : ∀ i, Y i ⟶ Z} {D E : qcohPseudofunctor.DescentData d}
    (e : D ≅ E) (i : ι) : (D.obj i).obj ≅ (E.obj i).obj :=
  (CategoryTheory.ObjectProperty.ι _).mapIso (DescentData.isoApp e i)

/-- The isomorphism of components at `i` is given by the component of `e.hom` at `i`. -/
@[simp]
lemma qcohDescentDataIsoApp_hom {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} {d : ∀ i, Y i ⟶ Z} {D E : qcohPseudofunctor.DescentData d}
    (e : D ≅ E) (i : ι) : (qcohDescentDataIsoApp e i).hom = (e.hom.hom i).hom :=
  -- The inclusion of quasi-coherent modules sends a morphism to its underlying module map.
  congrArg InducedCategory.Hom.hom (DescentData.isoApp_hom e i)

/-- The inverse isomorphism of components at `i` is given by the component of `e.inv` at `i`. -/
@[simp]
lemma qcohDescentDataIsoApp_inv {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} {d : ∀ i, Y i ⟶ Z} {D E : qcohPseudofunctor.DescentData d}
    (e : D ≅ E) (i : ι) : (qcohDescentDataIsoApp e i).inv = (e.inv.hom i).hom :=
  -- The inclusion of quasi-coherent modules sends a morphism to its underlying module map.
  congrArg InducedCategory.Hom.hom (DescentData.isoApp_inv e i)

/-- The forward and inverse components of a quasi-coherent descent isomorphism cancel
on the underlying modules. -/
lemma qcohDescentData_isoApp_hom_inv_id {ι : Type v} {Z : Scheme.{u}}
    {Y : ι → Scheme.{u}} {d : ∀ i, Y i ⟶ Z}
    {D E : qcohPseudofunctor.DescentData d} (e : D ≅ E) (i : ι) :
    (e.hom.hom i).hom ≫ (e.inv.hom i).hom = 𝟙 _ := by
  rw [← qcohDescentDataIsoApp_hom, ← qcohDescentDataIsoApp_inv, Iso.hom_inv_id]

/-- For a quasi-coherent module `M` that induces the descent datum `D` along the family `d`, the
isomorphism from the pullback of `M` along `d i` to the underlying module of `D.obj i`. -/
noncomputable def qcohPullbackIsoOfToDescentDataIso {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} {d : ∀ i, Y i ⟶ Z} {M : QuasicoherentSheaf Z}
    {D : qcohPseudofunctor.DescentData d} (e : (qcohPseudofunctor.toDescentData d).obj M ≅ D)
    (i : ι) : (Scheme.Modules.pullback (d i)).obj M.obj ≅ (D.obj i).obj :=
  -- By `qcohPseudofunctor_map_toFunctor_obj_obj` the pullback is the underlying module of the
  -- `i`-th component of the descent datum of `M`.
  qcohDescentDataIsoApp e i

/-- The comparison of the pullback of `M` with `D.obj i` is the component of `e.hom`
at `i`. -/
@[simp]
lemma qcohPullbackIsoOfToDescentDataIso_hom {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} {d : ∀ i, Y i ⟶ Z} {M : QuasicoherentSheaf Z}
    {D : qcohPseudofunctor.DescentData d} (e : (qcohPseudofunctor.toDescentData d).obj M ≅ D)
    (i : ι) : (qcohPullbackIsoOfToDescentDataIso e i).hom = (e.hom.hom i).hom :=
  qcohDescentDataIsoApp_hom e i

/-- The inverse comparison of the pullback of `M` with `D.obj i` is the component of `e.inv`
at `i`. -/
@[simp]
lemma qcohPullbackIsoOfToDescentDataIso_inv {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} {d : ∀ i, Y i ⟶ Z} {M : QuasicoherentSheaf Z}
    {D : qcohPseudofunctor.DescentData d} (e : (qcohPseudofunctor.toDescentData d).obj M ≅ D)
    (i : ι) : (qcohPullbackIsoOfToDescentDataIso e i).inv = (e.inv.hom i).hom :=
  qcohDescentDataIsoApp_inv e i

section SectionPullback

open MonoidalCategory Pseudofunctor.LocallyDiscreteOpToCat

variable {ι : Type v} {Z : Scheme.{u}} {Y : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z)
  {Z' : Scheme.{u}} {Y' : ι → Scheme.{u}} (d' : ∀ i, Y' i ⟶ Z')
  (σ : Z' ⟶ Z) (σ' : ∀ i, Y' i ⟶ Y i) (w : ∀ i, σ' i ≫ d i = d' i ≫ σ)

/-- On modules, the restricted descent transition is conjugated by the square comparisons. -/
lemma qcohPseudofunctor_pullFunctorObjHom_hom_eq
    (D : qcohPseudofunctor.DescentData d)
    {W : Scheme.{u}} {W' : Scheme.{u}} (r : W' ⟶ W)
    (q : W ⟶ Z) (q' : W' ⟶ Z')
    {i j : ι} (a : W ⟶ Y i) (b : W ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q)
    (a' : W' ⟶ Y' i) (b' : W' ⟶ Y' j) (ha' : a' ≫ d' i = q') (hb' : b' ≫ d' j = q')
    (wa : r ≫ a = a' ≫ σ' i) (wb : r ≫ b = b' ≫ σ' j) :
    (DescentData.pullFunctorObjHom (α := id) w D q' a' b' ha' hb').hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk wa)).inv.app (D.obj i).obj ≫
        (Scheme.Modules.pullback r).map (D.hom q a b ha hb).hom ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk wb)).hom.app (D.obj j).obj :=
  -- The descent formula names its two outer factors with `let`. They unfold to the factors in the
  -- formula for quasi-coherent modules, so `trans` composes the two equations.
  (congrArg InducedCategory.Hom.hom
    (DescentData.pullFunctorObjHom_eq_mapComp_inv_comp_pullHom_comp_mapComp_hom
      d d' σ σ' w D r q q' a b ha hb a' b' ha' hb' wa wb)).trans
    (qcohPseudofunctor_mapComp_inv_comp_pullHom_comp_mapComp_hom_hom wa wb (D.hom q a b ha hb))

/-- The underlying module map of the descent comparison is the pullback square comparison. -/
@[simp]
lemma qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_hom_hom_hom
    (M : qcohPseudofunctor.obj (.mk (op Z))) (i : ι) :
    (((DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor (α := id) w).hom.app
      M).hom i).hom = (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (w i))).hom.app
        M.obj := by
  let square := (CommSq.mk (w i)).op.toLoc
  rw [DescentData.toDescentDataCompPullFunctorIso_hom_app_hom]
  let q := d' i ≫ σ
  have h := qcohPseudofunctor.isoMapOfCommSq_eq square q.op.toLoc rfl
  rw [h]
  have h₁ := qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom (d i) (σ' i) q (w i) M
  have h₂ := qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom σ (d' i) q rfl M
  refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ?_
  refine Eq.trans ?_ (Scheme.Modules.pullbackCompIsoOfCommSq_hom_app (CommSq.mk (w i)) M.obj).symm
  simp only [Scheme.Modules.pullbackCongr_refl, Iso.refl_inv]
  let a := (Scheme.Modules.pullbackComp (σ' i) (d i)).hom.app M.obj
  let b := (Scheme.Modules.pullbackCongr (w i)).hom.app M.obj
  let c := (Scheme.Modules.pullbackComp (d' i) σ).inv.app M.obj
  -- Identify the endpoint of `mapComp'` with the corresponding pullback module.
  change (a ≫ b) ≫ (𝟙 _ ≫ c) = a ≫ b ≫ c
  rw [Category.id_comp, Category.assoc]

/-- The inverse descent comparison acts by the inverse pullback square comparison. -/
@[simp]
lemma qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_inv_hom_hom
    (M : qcohPseudofunctor.obj (.mk (op Z))) (i : ι) :
    (((DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor (α := id) w).inv.app
      M).hom i).hom = (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (w i))).inv.app
        M.obj := by
  let c := (DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor (α := id) w).app M
  let e := (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (w i))).app M.obj
  have h : (c.inv.hom i).hom ≫ (c.hom.hom i).hom = 𝟙 _ := by
    simpa only [Iso.symm_hom, Iso.symm_inv] using qcohDescentData_isoApp_hom_inv_id c.symm i
  have hh : (c.hom.hom i).hom = e.hom :=
    qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_hom_hom_hom d d' σ σ' w M i
  apply (cancel_mono e.hom).mp
  exact (congrArg ((c.inv.hom i).hom ≫ ·) hh.symm).trans (h.trans e.inv_hom_id.symm)

end SectionPullback

end Descent

end TauCeti.AlgebraicGeometry
