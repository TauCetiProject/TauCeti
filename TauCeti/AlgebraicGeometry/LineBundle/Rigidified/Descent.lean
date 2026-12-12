/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Trivialization
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent of section rigidifications

Compatibility of the trivializations along a section allows them to descend through the
quasi-coherent pullback comparisons. Rigid overlap sections also ensure that local
isomorphisms of rigidified line bundles agree and descend.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Pseudofunctor
open Pseudofunctor.LocallyDiscreteOpToCat

namespace TauCeti.AlgebraicGeometry.Descent

open _root_.AlgebraicGeometry

universe u v

/-- The canonical transitions of a global rigidified line bundle preserve the local
rigidifications. -/
theorem pullback_map_ofObj_hom_comp_pullbackRigidification {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z) (M : QuasicoherentSheaf Z)
    {Z' V V' : Scheme.{u}} {Y' : ι → Scheme.{u}}
    {s : Z' ⟶ Z} {r : V' ⟶ V} (t : ∀ i, Y' i ⟶ Y i)
    (d' : ∀ i, Y' i ⟶ Z') (wd : ∀ i, t i ≫ d i = d' i ≫ s)
    (q : V ⟶ Z) (q' : V' ⟶ Z')
    {i j : ι} (a : V ⟶ Y i) (b : V ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q)
    (a' : V' ⟶ Y' i) (b' : V' ⟶ Y' j) (ha' : a' ≫ d' i = q') (hb' : b' ≫ d' j = q')
    (wa : r ≫ a = a' ≫ t i) (wb : r ≫ b = b' ≫ t j)
    (α : (Scheme.Modules.pullback s).obj M.obj ≅ 𝟙_ Z'.Modules) :
    (Scheme.Modules.pullback r).map
      ((DescentData.ofObj (F := qcohPseudofunctor) (f := d) M).hom q a b ha hb).hom ≫
      (RigidifiedLineBundle.pullbackRigidification wb ((Scheme.Modules.pullback (d j)).obj M.obj)
        (RigidifiedLineBundle.pullbackRigidification (wd j) M.obj α)).hom =
        (RigidifiedLineBundle.pullbackRigidification wa ((Scheme.Modules.pullback (d i)).obj M.obj)
          (RigidifiedLineBundle.pullbackRigidification (wd i) M.obj α)).hom := by
  let jIso := (Scheme.Modules.pullbackComp b (d j)).app M.obj ≪≫
    (Scheme.Modules.pullbackCongr hb).app M.obj
  have hh := qcohPseudofunctor_ofObj_hom_hom d M q a b ha hb
  have hi := RigidifiedLineBundle.pullbackRigidification_comp_of_eq wa (wd i) ha ha' M.obj α
  have hj := RigidifiedLineBundle.pullbackRigidification_comp_of_eq wb (wd j) hb hb' M.obj α
  rw [hh]
  -- The inverse transition cancels the comparison on the second cover member.
  let F := Scheme.Modules.pullback r
  have wq : r ≫ q = q' ≫ s := by
    rw [← ha, ← ha']
    exact ((CommSq.mk wa).vert_comp (CommSq.mk (wd i))).w
  let β := (RigidifiedLineBundle.pullbackRigidification wq M.obj α).hom
  let iMap := (Scheme.Modules.pullbackComp a (d i)).hom.app M.obj ≫
    (Scheme.Modules.pullbackCongr ha).hom.app M.obj
  have cancellation : F.map (iMap ≫ jIso.inv) ≫ F.map jIso.hom ≫ β = F.map iMap ≫ β := by
    rw [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [← hj]
  calc
    -- The two comparisons for the second member are precisely the hom and inverse of `jIso`.
    _ = F.map (iMap ≫ jIso.inv) ≫ F.map jIso.hom ≫ β := (rfl)
    _ = _ := by rw [cancellation, hi]

/-- The canonical transition between the local pullbacks of a rigidified line bundle. -/
def canonicalRigidifiedTransition {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z)
    {Z' V V' : Scheme.{u}} {Y' : ι → Scheme.{u}}
    {s : Z' ⟶ Z} {r : V' ⟶ V} (t : ∀ i, Y' i ⟶ Y i)
    (d' : ∀ i, Y' i ⟶ Z') (wd : ∀ i, t i ≫ d i = d' i ≫ s)
    (q : V ⟶ Z) (q' : V' ⟶ Z')
    {i j : ι} (a : V ⟶ Y i) (b : V ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q)
    (a' : V' ⟶ Y' i) (b' : V' ⟶ Y' j) (ha' : a' ≫ d' i = q') (hb' : b' ≫ d' j = q')
    (wa : r ≫ a = a' ≫ t i) (wb : r ≫ b = b' ≫ t j) (L : RigidifiedLineBundle s) :
    RigidifiedIso ((L.pullback (wd i)).pullback wa) ((L.pullback (wd j)).pullback wb) := by
  let M := (InvertibleSheaf.toQuasicoherent Z).obj L.lineBundle
  let D := DescentData.ofObj (F := qcohPseudofunctor) (f := d) M
  refine ⟨(SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.mapIso (D.iso q a b ha hb), ?_⟩
  exact pullback_map_ofObj_hom_comp_pullbackRigidification d M t d' wd q q' a b ha hb
    a' b' ha' hb' wa wb L.rigidification

/-- The underlying isomorphism of the rigidified transition is the descent transition. -/
@[simp]
lemma canonicalRigidifiedTransition_iso {Z : Scheme.{u}} {ι : Type v}
    {Y : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z)
    {Z' V V' : Scheme.{u}} {Y' : ι → Scheme.{u}}
    {s : Z' ⟶ Z} {r : V' ⟶ V} (t : ∀ i, Y' i ⟶ Y i)
    (d' : ∀ i, Y' i ⟶ Z') (wd : ∀ i, t i ≫ d i = d' i ≫ s)
    (q : V ⟶ Z) (q' : V' ⟶ Z')
    {i j : ι} (a : V ⟶ Y i) (b : V ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q)
    (a' : V' ⟶ Y' i) (b' : V' ⟶ Y' j) (ha' : a' ≫ d' i = q') (hb' : b' ≫ d' j = q')
    (wa : r ≫ a = a' ≫ t i) (wb : r ≫ b = b' ≫ t j) (L : RigidifiedLineBundle s) :
    (canonicalRigidifiedTransition d t d' wd q q' a b ha hb a' b' ha' hb' wa wb L).iso =
      (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.mapIso
        ((DescentData.ofObj (F := qcohPseudofunctor) (f := d)
          ((InvertibleSheaf.toQuasicoherent Z).obj L.lineBundle)).iso q a b ha hb) :=
  (rfl)

variable {ι : Type v} {Z : Scheme.{u}} {Y : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z)

variable {Z' : Scheme.{u}} {Y' : ι → Scheme.{u}} (d' : ∀ i, Y' i ⟶ Z')
  (σ : Z' ⟶ Z) (σ' : ∀ i, Y' i ⟶ Y i) (w : ∀ i, σ' i ≫ d i = d' i ≫ σ)

/-- Compatibility of two local trivializations on a specified overlap. -/
def TrivializationsCompatibleAt (D : qcohPseudofunctor.DescentData d)
    (α : ∀ i, (Scheme.Modules.pullback (σ' i)).obj (D.obj i).obj ≅ 𝟙_ (Y' i).Modules)
    {W : Scheme.{u}} (q : W ⟶ Z') {i j : ι}
    (a : W ⟶ Y' i) (b : W ⟶ Y' j) (ha : a ≫ d' i = q) (hb : b ≫ d' j = q) : Prop :=
  (((DescentData.pullFunctor qcohPseudofunctor (α := id) w).obj D).hom q a b ha hb).hom ≫
    (Scheme.Modules.pullback b).map (α j).hom ≫ (Scheme.Modules.pullbackObjUnitIso b).hom =
      (Scheme.Modules.pullback a).map (α i).hom ≫ (Scheme.Modules.pullbackObjUnitIso a).hom

/-- The underlying module equation expressing compatibility on a specified overlap. -/
theorem trivializationsCompatibleAt_iff (D : qcohPseudofunctor.DescentData d)
    (α : ∀ i, (Scheme.Modules.pullback (σ' i)).obj (D.obj i).obj ≅ 𝟙_ (Y' i).Modules)
    {W : Scheme.{u}} (q : W ⟶ Z') {i j : ι}
    (a : W ⟶ Y' i) (b : W ⟶ Y' j) (ha : a ≫ d' i = q) (hb : b ≫ d' j = q) :
    TrivializationsCompatibleAt d d' σ σ' w D α q a b ha hb ↔
      (((DescentData.pullFunctor qcohPseudofunctor (α := id) w).obj D).hom q a b ha hb).hom ≫
        (Scheme.Modules.pullback b).map (α j).hom ≫ (Scheme.Modules.pullbackObjUnitIso b).hom =
          (Scheme.Modules.pullback a).map (α i).hom ≫
            (Scheme.Modules.pullbackObjUnitIso a).hom :=
  Iff.rfl

/-- The local trivializations agree on every overlap. -/
def CompatibleTrivializations (D : qcohPseudofunctor.DescentData d)
    (α : ∀ i, (Scheme.Modules.pullback (σ' i)).obj (D.obj i).obj ≅ 𝟙_ (Y' i).Modules)
    : Prop :=
    ∀ ⦃W : Scheme.{u}⦄ (q : W ⟶ Z') ⦃i j : ι⦄
      (a : W ⟶ Y' i) (b : W ⟶ Y' j) (ha : a ≫ d' i = q) (hb : b ≫ d' j = q),
      TrivializationsCompatibleAt d d' σ σ' w D α q a b ha hb

/-- Compatibility of the family is compatibility on each overlap. -/
theorem compatibleTrivializations_iff (D : qcohPseudofunctor.DescentData d)
    (α : ∀ i, (Scheme.Modules.pullback (σ' i)).obj (D.obj i).obj ≅ 𝟙_ (Y' i).Modules) :
    CompatibleTrivializations d d' σ σ' w D α ↔
      ∀ ⦃W : Scheme.{u}⦄ (q : W ⟶ Z') ⦃i j : ι⦄
        (a : W ⟶ Y' i) (b : W ⟶ Y' j) (ha : a ≫ d' i = q) (hb : b ≫ d' j = q),
        TrivializationsCompatibleAt d d' σ σ' w D α q a b ha hb :=
  Iff.rfl

/-- A transition on a lifted overlap proves compatibility downstairs. -/
theorem trivializationsCompatibleAt_of_lift
    (D : qcohPseudofunctor.DescentData d)
    (α : ∀ i, (Scheme.Modules.pullback (σ' i)).obj (D.obj i).obj ≅ 𝟙_ (Y' i).Modules)
    {W W' : Scheme.{u}} (r : W' ⟶ W) (q : W ⟶ Z) (q' : W' ⟶ Z')
    {i j : ι} (a : W ⟶ Y i) (b : W ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q)
    (a' : W' ⟶ Y' i) (b' : W' ⟶ Y' j) (ha' : a' ≫ d' i = q') (hb' : b' ≫ d' j = q')
    (wa : r ≫ a = a' ≫ σ' i) (wb : r ≫ b = b' ≫ σ' j)
    (hδ : (Scheme.Modules.pullback r).map (D.hom q a b ha hb).hom ≫
      (RigidifiedLineBundle.pullbackRigidification wb (D.obj j).obj (α j)).hom =
      (RigidifiedLineBundle.pullbackRigidification wa (D.obj i).obj (α i)).hom) :
    TrivializationsCompatibleAt d d' σ σ' w D α q' a' b' ha' hb' := by
  subst q'
  have hom := DescentData.pullFunctorObj_hom (α := id) w D W' (a' ≫ d' i) i j a' b' rfl hb'
  have comp := qcohPseudofunctor_pullFunctorObjHom_hom_eq d d' σ σ' w D r q (a' ≫ d' i)
    a b ha hb a' b' rfl hb' wa wb
  have eq := (congrArg InducedCategory.Hom.hom hom).trans comp
  apply (trivializationsCompatibleAt_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
  exact (congrArg (fun x ↦ x ≫ (Scheme.Modules.pullback b').map (α j).hom ≫
    (Scheme.Modules.pullbackObjUnitIso b').hom) eq).trans
      (RigidifiedLineBundle.pullbackCompIsoOfCommSq_inv_comp_pullback_map_comp_pullbackObjUnitIso
        wa wb (α i) (α j) (D.hom q a b ha hb).hom hδ)

/-- Trivialize the descent datum of the restricted global module. -/
def sectionTrivializationData (D : qcohPseudofunctor.DescentData d)
    (α : ∀ i, (Scheme.Modules.pullback (σ' i)).obj (D.obj i).obj ≅ 𝟙_ (Y' i).Modules)
    (hα : CompatibleTrivializations d d' σ σ' w D α)
    (M : qcohPseudofunctor.obj (.mk (op Z)))
    (e : (qcohPseudofunctor.toDescentData d).obj M ≅ D) :
    (qcohPseudofunctor.toDescentData d').obj
        ((qcohPseudofunctor.map σ.op.toLoc).toFunctor.obj M) ≅
      (qcohPseudofunctor.toDescentData d').obj (qcohUnit Z') :=
  ((DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor (α := id) w).app M).symm ≪≫
    (DescentData.pullFunctor qcohPseudofunctor (α := id) w).mapIso e ≪≫
      descentIsoToUnit d' _ α hα

/-- The underlying component of the descent trivialization. -/
@[simp]
lemma sectionTrivializationData_hom_hom
    (D : qcohPseudofunctor.DescentData d)
    (α : ∀ i, (Scheme.Modules.pullback (σ' i)).obj (D.obj i).obj ≅ 𝟙_ (Y' i).Modules)
    (hα : CompatibleTrivializations d d' σ σ' w D α)
    (M : qcohPseudofunctor.obj (.mk (op Z)))
    (e : (qcohPseudofunctor.toDescentData d).obj M ≅ D) (i : ι) :
    ((sectionTrivializationData d d' σ σ' w D α hα M e).hom.hom i).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (w i))).inv.app M.obj ≫
        (Scheme.Modules.pullback (σ' i)).map (e.hom.hom i).hom ≫
        (α i).hom ≫ (Scheme.Modules.pullbackObjUnitIso (d' i)).inv := by
  let c := (DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor (α := id) w).app M
  let G := DescentData.pullFunctor qcohPseudofunctor (α := id) w
  let m := ((G.mapIso e).hom.hom i)
  let n := ((descentIsoToUnit d' (G.obj D) α hα).hom.hom i)
  have h := descentIsoToUnit_hom_hom d'
    ((DescentData.pullFunctor qcohPseudofunctor (α := id) w).obj D) α hα i
  simp only [sectionTrivializationData, Iso.trans_hom, Iso.symm_hom, DescentData.comp_hom]
  refine (InducedCategory.comp_hom (c.inv.hom i) (m ≫ n)).trans ?_
  refine (congrArg (fun k ↦ (c.inv.hom i).hom ≫ k) (InducedCategory.comp_hom m n)).trans ?_
  have hm_map : m = (qcohPseudofunctor.map (σ' i).op.toLoc).toFunctor.map (e.hom.hom i) := by
    rw [show m = ((G.map e.hom).hom i) from by simp only [m, Functor.mapIso_hom]]
    exact DescentData.pullFunctor_map_hom qcohPseudofunctor w e.hom i
  have hm : m.hom = (Scheme.Modules.pullback (σ' i)).map (e.hom.hom i).hom :=
    (congrArg InducedCategory.Hom.hom hm_map).trans
      (qcohPseudofunctor_map_toFunctor_map_hom (σ' i).op.toLoc (e.hom.hom i))
  rw [hm, h]
  simp only [c, Iso.app_inv, qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_inv_hom_hom]
  -- The forward projection of the composed isomorphism uses the inverse of its second factor.
  rfl

/-- The glued trivialization recovers each specified local rigidification. -/
lemma pullbackRigidification_glueTrivialization
    (D : qcohPseudofunctor.DescentData d)
    (α : ∀ i, (Scheme.Modules.pullback (σ' i)).obj (D.obj i).obj ≅ 𝟙_ (Y' i).Modules)
    (hα : CompatibleTrivializations d d' σ σ' w D α)
    (M : qcohPseudofunctor.obj (.mk (op Z)))
    (e : (qcohPseudofunctor.toDescentData d).obj M ≅ D)
    (hc : Sieve.ofArrows Y' d' ∈ Scheme.fpqcTopology Z') (i : ι) :
    (Scheme.Modules.pullback (σ' i)).map (e.hom.hom i).hom ≫ (α i).hom =
      (RigidifiedLineBundle.pullbackRigidification (w i) M.obj
        (glueTrivialization d' hc _ (sectionTrivializationData d d' σ σ' w D α hα M e))).hom := by
  let F := qcohPseudofunctor
  let c := (DescentData.toDescentDataCompPullFunctorIso F (α := id) w).app M
  let δ := sectionTrivializationData d d' σ σ' w D α hα M e
  let γ := glueTrivialization d' hc _ δ
  have hγ : (Scheme.Modules.pullback (d' i)).map γ.hom = (δ.hom.hom i).hom :=
    pullback_map_glueTrivialization_hom d' hc _ δ i
  have hc₁ : (c.hom.hom i).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (w i))).hom.app M.obj :=
    qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_hom_hom_hom d d' σ σ' w M i
  have hc₂ : (c.inv.hom i).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (w i))).inv.app M.obj :=
    qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_inv_hom_hom d d' σ σ' w M i
  have hh : (δ.hom.hom i).hom = (c.inv.hom i).hom ≫
      (Scheme.Modules.pullback (σ' i)).map (e.hom.hom i).hom ≫
      (α i).hom ≫ (Scheme.Modules.pullbackObjUnitIso (d' i)).inv :=
    by
      rw [hc₂]
      exact sectionTrivializationData_hom_hom d d' σ σ' w D α hα M e i
  have hr' :=
    RigidifiedLineBundle.pullbackRigidification_hom_eq_pullbackCompIsoOfCommSq (w i) M.obj γ
  have h : (c.hom.hom i).hom ≫ (c.inv.hom i).hom = 𝟙 _ := by
    have hcomp := congrArg (fun φ ↦ φ.hom i) c.hom_inv_id
    simp only [DescentData.comp_hom, DescentData.id_hom] at hcomp
    exact (InducedCategory.comp_hom _ _).symm.trans
      ((congrArg InducedCategory.Hom.hom hcomp).trans (InducedCategory.id_hom _))
  -- Use the local name for the glued sheaf isomorphism in the stated equality.
  change _ = (RigidifiedLineBundle.pullbackRigidification (w i) M.obj γ).hom
  rw [hr', ← hc₁]
  symm
  refine (congrArg (fun m ↦ (c.hom.hom i).hom ≫ m ≫
    (Scheme.Modules.pullbackObjUnitIso (d' i)).hom) (hγ.trans hh)).trans ?_
  have cancel {A B C E U : (Y' i).Modules} (p : A ⟶ B) (q : B ⟶ A)
      (x : A ⟶ C) (y : C ⟶ E) (u : U ≅ E) (hpq : p ≫ q = 𝟙 A) :
      p ≫ (q ≫ x ≫ y ≫ u.inv) ≫ u.hom = x ≫ y := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, hpq, Category.id_comp]
  exact cancel _ _ _ _ _ h

/-- A map to a chosen overlap along which line bundles are rigidified, compatible with the
sections on the two cover members. -/
structure SectionOnOverlap {Z B : Scheme.{u}} {ι : Type v} {Y T : ι → Scheme.{u}}
    {d : ∀ i, Y i ⟶ Z} (g : ∀ i, T i ⟶ B) (s : B ⟶ Z) (t : ∀ i, T i ⟶ Y i)
    {i j : ι} (sq : ChosenPullback (d i) (d j)) where
  /-- The source scheme of the map to the overlap. -/
  scheme : Scheme.{u}
  /-- The map to the chosen overlap along which line bundles are rigidified. -/
  sectionMap : scheme ⟶ sq.pullback
  /-- Every line bundle rigidified along the map has trivial rigidified automorphisms. -/
  rigid : ∀ P : RigidifiedLineBundle sectionMap, P.autSubgroup = ⊥
  /-- The map to the section scheme on the first cover member. -/
  first : scheme ⟶ T i
  /-- The map to the section scheme on the second cover member. -/
  second : scheme ⟶ T j
  /-- The two maps to the section schemes agree after composition to the base. -/
  condition : first ≫ g i = second ≫ g j
  /-- The first overlap projection agrees with the map through the first section. -/
  first_comm : sectionMap ≫ sq.p₁ = first ≫ t i
  /-- The second overlap projection agrees with the map through the second section. -/
  second_comm : sectionMap ≫ sq.p₂ = second ≫ t j

/-- The functor taking a quasi-coherent sheaf to its descent datum on chosen pullbacks. -/
private abbrev coverDescentFunctor {Z : Scheme.{u}} {ι : Type v} {Y : ι → Scheme.{u}}
    (d : ∀ i, Y i ⟶ Z) (sq : ∀ i j, ChosenPullback (d i) (d j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)) :=
  qcohPseudofunctor.toDescentData d ⋙
    (Pseudofunctor.DescentData'.descentDataEquivalence qcohPseudofunctor sq sq₃).inverse

/-- Local rigidified isomorphisms induce an isomorphism between the underlying descent data. -/
private def coverDescentIso {Z B : Scheme.{u}} {ι : Type v}
    {Y T : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z) (g : ∀ i, T i ⟶ B)
    (s : B ⟶ Z) (t : ∀ i, T i ⟶ Y i) (w : ∀ i, t i ≫ d i = g i ≫ s)
    (sq : ∀ i j, ChosenPullback (d i) (d j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
    (O : ∀ i j, SectionOnOverlap g s t (sq i j))
    (L M : RigidifiedLineBundle s)
    (e : ∀ i, RigidifiedIso (L.pullback (w i)) (M.pullback (w i))) :
    (coverDescentFunctor d sq sq₃).obj ((InvertibleSheaf.toQuasicoherent Z).obj L.lineBundle) ≅
      (coverDescentFunctor d sq sq₃).obj ((InvertibleSheaf.toQuasicoherent Z).obj M.lineBundle) :=
    Pseudofunctor.DescentData'.isoMk (fun i ↦ ObjectProperty.isoMk _ (e i).iso) (fun i j ↦ by
      let U := O i j
      let ρ (P : RigidifiedLineBundle s) :=
        canonicalRigidifiedTransition d t g w (sq i j).p
          (U.first ≫ g i) (sq i j).p₁ (sq i j).p₂ (sq i j).hp₁
          ((sq i j).condition.symm.trans (sq i j).hp₁) U.first U.second rfl
          U.condition.symm U.first_comm U.second_comm P
      let x := ((e i).pullback U.first_comm).trans (ρ M)
      let y := (ρ L).trans ((e j).pullback U.second_comm)
      have e' : x = y :=
        RigidifiedLineBundle.rigidifiedIso_eq_of_autSubgroup_eq_bot _ (U.rigid _) x y
      apply ObjectProperty.hom_ext
      have hxy := congrArg (fun z ↦ z.iso.hom) e'
      simp only [x, y, ρ, RigidifiedIso.trans_iso, RigidifiedIso.pullback_iso,
        canonicalRigidifiedTransition_iso] at hxy
      exact hxy)

/-- The component of the descent isomorphism is the given local isomorphism on modules. -/
private theorem coverDescentIso_hom_hom {Z B : Scheme.{u}} {ι : Type v}
    {Y T : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z) (g : ∀ i, T i ⟶ B)
    (s : B ⟶ Z) (t : ∀ i, T i ⟶ Y i) (w : ∀ i, t i ≫ d i = g i ≫ s)
    (sq : ∀ i j, ChosenPullback (d i) (d j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
    (O : ∀ i j, SectionOnOverlap g s t (sq i j))
    (L M : RigidifiedLineBundle s)
    (e : ∀ i, RigidifiedIso (L.pullback (w i)) (M.pullback (w i))) (i : ι) :
    (((coverDescentIso d g s t w sq sq₃ O L M e).hom.hom i).hom) = (e i).iso.hom := by
  -- The local morphisms are the components supplied to `DescentData'.isoMk`.
  unfold coverDescentIso
  rfl

/-- Rigidified line-bundle classes agree if they are isomorphic on an fpqc cover with
rigid overlap sections. -/
theorem _root_.TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.mk_eq_mk_of_cover
    {Z B : Scheme.{u}} {ι : Type v}
    {Y T : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z) (g : ∀ i, T i ⟶ B)
    (s : B ⟶ Z) (t : ∀ i, T i ⟶ Y i) (w : ∀ i, t i ≫ d i = g i ≫ s)
    (sq : ∀ i j, ChosenPullback (d i) (d j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
    (O : ∀ i j, SectionOnOverlap g s t (sq i j))
    (hd : Sieve.ofArrows Y d ∈ Scheme.fpqcTopology Z)
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology B)
    (L M : RigidifiedLineBundle s)
    (e : ∀ i, RigidifiedIso (L.pullback (w i)) (M.pullback (w i))) :
    RigidifiedLineBundleClass.mk L = RigidifiedLineBundleClass.mk M := by
  let Q (P : RigidifiedLineBundle s) := (InvertibleSheaf.toQuasicoherent Z).obj P.lineBundle
  let E := Pseudofunctor.DescentData'.descentDataEquivalence qcohPseudofunctor sq sq₃
  let hD := qcohPseudofunctor.fullyFaithfulToDescentData d hd
  let hE := Functor.FullyFaithful.ofFullyFaithful E.inverse
  let η := coverDescentIso d g s t w sq sq₃ O L M e
  let δ := hE.preimageIso η
  let e₀ : L.lineBundle.obj ≅ M.lineBundle.obj :=
    (SheafOfModules.isQuasicoherent Z.ringCatSheaf).ι.mapIso (hD.preimageIso δ)
  refine RigidifiedLineBundleClass.mk_eq_mk_iff.mpr ⟨⟨e₀, ?_⟩⟩
  let A : QuasicoherentSheaf B := (qcohPseudofunctor.map s.op.toLoc).toFunctor.obj (Q L)
  apply pullback_hom_ext_of_mem_fpqcTopology (M := A) (N := qcohUnit B) g hg
  intro i
  have hm : (Scheme.Modules.pullback (d i)).map e₀.hom = (e i).iso.hom := by
    have h := congrArg InducedCategory.Hom.hom (DescentData.toDescentData_preimage_hom hD δ.hom i)
    have h' := congrArg (fun φ ↦ (φ.hom i).hom) (hE.map_preimage η.hom)
    simp only [E, Pseudofunctor.DescentData'.descentDataEquivalence,
      Pseudofunctor.DescentData'.fromDescentDataFunctor_map_hom] at h'
    exact (qcohPseudofunctor_map_toFunctor_map_hom
      (d i).op.toLoc (hD.preimage δ.hom)).symm.trans
      ((h.trans h').trans (coverDescentIso_hom_hom d g s t w sq sq₃ O L M e i))
  have h := (e i).comm
  -- Expand the two local rigidifications to apply the pullback comparison for the glued map.
  change (Scheme.Modules.pullback (t i)).map (e i).iso.hom ≫
      (RigidifiedLineBundle.pullbackRigidification (w i) M.lineBundle.obj M.rigidification).hom =
    (RigidifiedLineBundle.pullbackRigidification (w i) L.lineBundle.obj L.rigidification).hom at h
  rw [← hm] at h
  exact RigidifiedLineBundle.pullback_map_pullback_map_comp_eq_of_pullbackRigidification
    (w i) e₀.hom L.rigidification M.rigidification h

end TauCeti.AlgebraicGeometry.Descent
