/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.Stack.Basic
import TauCeti.CategoryTheory.Sites.Descent.DescentData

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
* `TauCeti.AlgebraicGeometry.Descent.isQuasicoherent`: quasi-coherence, as a property of objects
  of `modulesPseudofunctor` closed under pullback and isomorphisms.
* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor`: `T ↦ QuasicoherentSheaf T` with pullback.
* `TauCeti.AlgebraicGeometry.Descent.qcohDescentDataHom`: the gluing morphisms `u^* E ⟶ v^* E` of a
  descent datum along `f` on underlying modules, for `u ≫ f = v ≫ f`, with
  `qcohDescentDataHom_self`, `qcohDescentDataHom_comp`,
  `pullbackComp_inv_app_comp_pullback_map_qcohDescentDataHom` (compatibility with pullback) and
  `qcohDescentDataHom_ofObj` (the descent datum of a pulled-back module).
* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_toDescentData_obj_hom`: a transition of
  canonical descent data is the commutative-square comparison of module pullbacks.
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

universe u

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

open Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat in
/-- On any overlap square, the transition of the canonical quasi-coherent descent datum is the
comparison of the two composite module pullbacks. -/
lemma qcohPseudofunctor_toDescentData_obj_hom {ι : Type*} {S Y : Scheme.{u}} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) {i j : ι} {a : Y ⟶ X i} {b : Y ⟶ X j}
    (sq : CommSq a b (f i) (f j)) (M : QuasicoherentSheaf S) :
    (((qcohPseudofunctor.toDescentData f).obj M).hom
      (a ≫ f i) a b rfl sq.w.symm).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app M.obj := by
  have h := Pseudofunctor.DescentData.toDescentData_obj_hom (F := qcohPseudofunctor)
    (f := f) (M := M) (a ≫ f i) a b rfl sq.w.symm
  refine (congrArg (fun z ↦ z.hom) h).trans ?_
  -- The two components of the named descent formula are the inv and hom of mapComp'.
  change ((qcohPseudofunctor.mapComp' (f i).op.toLoc a.op.toLoc (a ≫ f i).op.toLoc
      (by rfl)).inv.toNatTrans.app M).hom ≫
    ((qcohPseudofunctor.mapComp' (f j).op.toLoc b.op.toLoc (a ≫ f i).op.toLoc
      (by rw [sq.w]; rfl)).hom.toNatTrans.app M).hom = _
  have hid : (pullbackCongr (rfl : a ≫ f i = a ≫ f i)).hom.app M.obj = 𝟙 _ :=
    pullbackCongr_hom_app_rfl (a ≫ f i) M.obj
  have hinv : (pullbackCongr sq.w.symm).inv.app M.obj = (pullbackCongr sq.w).hom.app M.obj :=
    pullbackCongr_inv_app sq.w.symm M.obj
  have left := qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom (f i) a _ rfl M
  have right := qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom (f j) b _ sq.w.symm M
  rw [hid, Category.comp_id] at left
  rw [hinv] at right
  exact (congrArg₂ (· ≫ ·) left right).trans (pullbackCompIsoOfCommSq_hom_app sq _).symm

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

end TauCeti.AlgebraicGeometry
