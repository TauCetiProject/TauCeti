/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
public import TauCeti.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Functor.Basic

/-!
# The groupoid core of a stack

The core of a category-valued pseudofunctor keeps the objects and isomorphisms of each fibre.
The category of descent data in the fibrewise core is equivalent to the core of the category of
ambient descent data. Thus effective descent for the ambient pseudofunctor gives effective
descent for its core.
-/

public section

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

universe u v u' v'

open Opposite
open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- Forgetting an isomorphism between pullbacks gives its underlying morphism. -/
@[simp]
lemma coreInclusion_mapPullHom {U V W : C} {M : F.core.obj (.mk (op U))}
    {N : F.core.obj (.mk (op V))} {a : W ⟶ U} {b : W ⟶ V}
    (φ : (F.core.map a.op.toLoc).toFunctor.obj M ⟶ (F.core.map b.op.toLoc).toFunctor.obj N) :
    F.coreInclusion.mapPullHom φ = φ.iso.hom := by
  rw [StrongTrans.mapPullHom_def]
  simp only [coreInclusion_naturality_inv_app, coreInclusion_naturality_hom_app]
  -- After forgetting the core arrow, both identities act on the ambient pullback objects.
  change 𝟙 _ ≫ φ.iso.hom ≫ 𝟙 _ = φ.iso.hom
  simp

section

variable {I : Type*} {S : C} {U : I → C} (f : ∀ i, U i ⟶ S)

/-- The comparison from descent data in the fibrewise core to the core of ambient descent data.
It sends transition and component isomorphisms to their underlying morphisms. -/
-- The public transition and map equations use its object's projections in their types.
@[expose]
noncomputable def coreDescentComparison : F.core.DescentData f ⥤ Core (F.DescentData f) :=
  letI : IsGroupoid (F.core.DescentData f) := F.core.descentData_isGroupoid f
  letI := Groupoid.ofIsGroupoid (C := F.core.DescentData f)
  Core.functorToCore (F.coreInclusion.mapDescentData f)

/-- The comparison retains the underlying objects of the descent datum. -/
@[simp]
lemma coreDescentComparison_obj_of_obj (D : F.core.DescentData f) (i : I) :
    ((F.coreDescentComparison f).obj D).of.obj i = (D.obj i).of := (rfl)

/-- The transition map of the comparison is the underlying morphism of the core transition. -/
@[simp]
lemma coreDescentComparison_obj_of_hom (D : F.core.DescentData f)
    {Y : C} (q : Y ⟶ S) {i j : I} (a : Y ⟶ U i) (b : Y ⟶ U j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((F.coreDescentComparison f).obj D).of.hom q a b ha hb = (D.hom q a b ha hb).iso.hom :=
  F.coreInclusion_mapPullHom _

/-- A component of the comparison on morphisms is the underlying component map. -/
@[simp]
lemma coreDescentComparison_map_iso_hom_hom {D E : F.core.DescentData f}
    (φ : D ⟶ E) (i : I) :
    ((F.coreDescentComparison f).map φ).iso.hom.hom i = (φ.hom i).iso.hom := (rfl)

private def coreLiftDescentDatum (D : F.DescentData f) : F.core.DescentData f where
  obj i := ⟨D.obj i⟩
  hom _ q _ _ a b ha hb := ⟨D.iso q a b ha hb⟩
  hom_self _ q _ a ha := Core.hom_ext (D.hom_self q a ha)
  hom_comp _ q _ _ _ a b c ha hb hc := Core.hom_ext (D.hom_comp q a b c ha hb hc)
  pullHom_hom _ _ g q q' hq i j a b ha hb ga gb hga hgb := by
    apply Core.hom_ext
    let M : F.core.obj (.mk (op (U i))) := ⟨D.obj i⟩
    let N : F.core.obj (.mk (op (U j))) := ⟨D.obj j⟩
    let φ : (F.core.map a.op.toLoc).toFunctor.obj M ⟶
        (F.core.map b.op.toLoc).toFunctor.obj N := ⟨D.iso q a b ha hb⟩
    have h := F.coreInclusion.mapPullHom_pullHom φ g ga gb hga hgb
    rw [F.coreInclusion_mapPullHom, F.coreInclusion_mapPullHom] at h
    exact h.trans (D.pullHom_hom g q q' hq a b ha hb ga gb hga hgb)

@[simp]
private lemma coreLiftDescentDatum_obj_of (D : F.DescentData f) (i : I) :
    ((F.coreLiftDescentDatum f D).obj i).of = D.obj i := (rfl)

@[simp]
private lemma coreLiftDescentDatum_hom_iso_hom (D : F.DescentData f)
    {Y : C} (q : Y ⟶ S) {i j : I} (a : Y ⟶ U i) (b : Y ⟶ U j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((F.coreLiftDescentDatum f D).hom q a b ha hb).iso.hom = D.hom q a b ha hb := (rfl)

private noncomputable def coreLiftDescentHom {D E : F.core.DescentData f}
    (φ : (F.coreDescentComparison f).obj D ⟶ (F.coreDescentComparison f).obj E) :
    D ⟶ E where
  hom i := ⟨DescentData.isoApp φ.iso i⟩
  comm := by
    intro Y q i j a b ha hb
    apply Core.hom_ext
    have h := DescentData.isoApp_hom_comm φ.iso q a b ha hb
    simp only [coreDescentComparison_obj_of_hom] at h
    rw [coreCategory_comp_iso, coreCategory_comp_iso]
    simp only [Iso.trans_hom]
    exact h

private lemma coreLiftDescentHom_hom_iso_hom {D E : F.core.DescentData f}
    (φ : (F.coreDescentComparison f).obj D ⟶ (F.coreDescentComparison f).obj E) (i : I) :
    ((F.coreLiftDescentHom f φ).hom i).iso.hom = φ.iso.hom.hom i :=
  DescentData.isoApp_hom φ.iso i

/-- Descent data in the core are equivalent to the core of the ambient descent data. -/
instance coreDescentComparison_isEquivalence : (F.coreDescentComparison f).IsEquivalence := by
  let h : (F.coreDescentComparison f).FullyFaithful := {
    preimage := F.coreLiftDescentHom f
    map_preimage φ := by
      apply Core.hom_ext
      ext i
      rw [coreDescentComparison_map_iso_hom_hom, coreLiftDescentHom_hom_iso_hom]
    preimage_map φ := by
      ext i
      apply Core.hom_ext
      rw [coreLiftDescentHom_hom_iso_hom, coreDescentComparison_map_iso_hom_hom] }
  have := h.full
  have := h.faithful
  refine { essSurj := ?_ }
  constructor
  intro D
  refine ⟨F.coreLiftDescentDatum f D.of, ⟨Core.isoMk
    (DescentData.isoMk (fun i ↦ Iso.refl (D.of.obj i)) ?_)⟩⟩
  intro Y q i j a b ha hb
  simp only [Iso.refl_hom, coreDescentComparison_obj_of_hom, coreLiftDescentDatum_hom_iso_hom]
  -- The local objects of the lifted datum agree with the ambient ones definitionally.
  exact Functor.map_id_comp_eq_comp_map_id (F.map a.op.toLoc).toFunctor
    (F.map b.op.toLoc).toFunctor rfl

/-- Taking the core commutes with assigning the descent datum of a global object. -/
noncomputable def coreToDescentDataIso :
    F.core.toDescentData f ⋙ F.coreDescentComparison f ≅ (F.toDescentData f).core :=
  NatIso.ofComponents
    (fun M ↦ Core.isoMk ((F.coreInclusion.toDescentDataCompMapDescentDataIso f).app M))
    (by
      intro M N φ
      apply Core.hom_ext
      exact (F.coreInclusion.toDescentDataCompMapDescentDataIso f).hom.naturality φ)

/-- The comparison on global objects retains the underlying ambient descent isomorphism. -/
@[simp]
theorem coreToDescentDataIso_hom_app_iso_hom (M : F.core.obj (.mk (op S))) :
    ((F.coreToDescentDataIso f).hom.app M).iso.hom =
      (F.coreInclusion.toDescentDataCompMapDescentDataIso f).hom.app M := (rfl)

/-- The inverse comparison retains the inverse ambient descent isomorphism. -/
@[simp]
theorem coreToDescentDataIso_inv_app_iso_hom (M : F.core.obj (.mk (op S))) :
    ((F.coreToDescentDataIso f).inv.app M).iso.hom =
      (F.coreInclusion.toDescentDataCompMapDescentDataIso f).inv.app M := (rfl)

/-- Descent in the fibrewise cores is effective when the ambient comparison induces an
equivalence on cores. -/
theorem isEquivalence_core_toDescentData [(F.toDescentData f).core.IsEquivalence] :
    (F.core.toDescentData f).IsEquivalence := by
  have : (F.core.toDescentData f ⋙ F.coreDescentComparison f).IsEquivalence :=
    Functor.isEquivalence_of_iso (F.coreToDescentDataIso f).symm
  exact Functor.isEquivalence_of_comp_right (F.core.toDescentData f) (F.coreDescentComparison f)

end

/-- Isomorphisms in a stack form a stack in groupoids. -/
instance core_isStack {J : GrothendieckTopology C} [F.IsStack J] : F.core.IsStack J :=
  .of_isStackFor fun _ R hR ↦ by
    rw [isStackFor_iff]
    -- `isStackFor_iff` uses the arrows of the sieve as the indexing family.
    let f := fun g : R.arrows.category ↦ g.obj.hom
    have := (F.isStackFor' R hR).isEquivalence
    have : (F.toDescentData f).core.IsEquivalence :=
      (F.toDescentData f).asEquivalence.core.isEquivalence_functor
    exact F.isEquivalence_core_toDescentData f

end CategoryTheory.Pseudofunctor
