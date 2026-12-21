/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence

/-!
# Functoriality and coherence for relative difference connections

Divisor enlargement and equivariant pullback of relative difference connections are
compatible in the following ways.

* `enlargeId` and `enlargeComp` show that enlarging along the identity inclusion or composing
  two enlargements agrees with the identity and composite enlargement functors.
* `enlargeEquivOfComplEq` turns two ideal sheaves with the same open complement into an
  equivalence of categories. This applies in particular to thickening a pole divisor,
  since positive powers of an ideal sheaf have the same support.
* `enlargePullbackIso` commutes divisor enlargement with equivariant pullback.
* `pullbackCongr`, `pullbackId` and `pullbackComp` compare congruent, identity and composite
  pullback.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry

universe u

noncomputable section

private lemma pullback_hom_comm_of_eq {X : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}
    {E F : RelativeDifferenceConnection σ I} {e : E.sheaf ≅ F.sheaf}
    (h : E.iso.hom =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map e.hom ≫
        F.iso.hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ).map e.inv)) :
    E.iso.hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ).map e.hom) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map e.hom ≫
        F.iso.hom := by
  apply (Iso.eq_comp_inv ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).mapIso
    ((FiniteLocallyFreeSheaf.pullback σ).mapIso e))).mp
  rw [Category.assoc]
  exact h

private lemma hom_comm_of_iso_hom_eq {X : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}
    {E F : RelativeDifferenceConnection σ I} (hs : E.sheaf = F.sheaf)
    (h : E.iso.hom = eqToHom (congrArg (fun S ↦
          (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj S) hs) ≫
        F.iso.hom ≫ eqToHom (congrArg (fun S ↦
          (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj
            ((FiniteLocallyFreeSheaf.pullback σ).obj S)) hs.symm)) :
    E.iso.hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ).map (eqToHom hs)) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map (eqToHom hs) ≫
        F.iso.hom := by
  apply pullback_hom_comm_of_eq (e := eqToIso hs)
  simpa only [eqToIso.hom, eqToIso.inv, eqToHom_map] using h

section Comparison

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {I : X.IdealSheafData}
  {J : Y.IdealSheafData}
  {F G : RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection τ J}

private def isoOfSheafEq (hs : ∀ E, (F.obj E).sheaf = (G.obj E).sheaf)
    (hi : ∀ E, (F.obj E).iso.hom =
      eqToHom (congrArg (fun S ↦
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι J.support.compl)).obj S) (hs E)) ≫
      (G.obj E).iso.hom ≫ eqToHom (congrArg (fun S ↦
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι J.support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback τ).obj S)) (hs E).symm))
    (hn : ∀ ⦃E E'⦄ (f : E ⟶ E'), (F.map f).hom.hom ≫ eqToHom (hs E') =
      eqToHom (hs E) ≫ (G.map f).hom.hom) : F ≅ G :=
  NatIso.ofComponents
    (fun E ↦ isoMk (eqToIso (hs E)) (hom_comm_of_iso_hom_eq (hs E) (hi E)))
    (fun f ↦ comp_isoMk_hom _ _ _ _ _ _ (hn f))

@[simp] private lemma isoOfSheafEq_hom (hs hi hn) (E : RelativeDifferenceConnection σ I) :
    ((isoOfSheafEq (F := F) (G := G) hs hi hn).hom.app E).hom.hom = eqToHom (hs E) :=
  isoMk_hom_hom_hom _ _

@[simp] private lemma isoOfSheafEq_inv (hs hi hn) (E : RelativeDifferenceConnection σ I) :
    ((isoOfSheafEq (F := F) (G := G) hs hi hn).inv.app E).hom.hom = eqToHom (hs E).symm :=
  isoMk_inv_hom_hom _ _

end Comparison

section Enlargement

variable {X : Scheme.{u}} (σ : X ⟶ X)

lemma enlargeIso_hom_eq_self (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    (enlargeIso σ (le_refl I.support.compl) E).hom = E.iso.hom := by
  rw [enlargeIso_hom_eq_restrictOpenHom, FiniteLocallyFreeSheaf.restrictOpenHom_rfl]

/-- Enlarging along the identity inclusion of pole complements is naturally isomorphic to the
identity functor. -/
def enlargeId (I : X.IdealSheafData) :
    enlarge σ (le_refl I.support.compl) ≅ 𝟭 (RelativeDifferenceConnection σ I) :=
  isoOfSheafEq (fun E ↦ enlarge_obj_sheaf σ (le_refl I.support.compl) E)
    (fun E ↦ by
        have hs := enlargeIso_hom_eq_self σ I E
        rw [enlarge_obj_iso, hs]
        exact eq_conj_eqToHom _)
    (fun _ _ f ↦ by
      simp only [enlarge_map_hom, Functor.id_map]
      exact (Category.comp_id f.hom.hom).trans (Category.id_comp _).symm)

@[simp] lemma enlargeId_hom_app_hom_hom (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    ((enlargeId σ I).hom.app E).hom.hom =
      eqToHom (enlarge_obj_sheaf σ (le_refl I.support.compl) E) := by
  simp only [enlargeId, isoOfSheafEq_hom]

@[simp] lemma enlargeId_inv_app_hom_hom (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    ((enlargeId σ I).inv.app E).hom.hom =
      eqToHom (enlarge_obj_sheaf σ (le_refl I.support.compl) E).symm := by
  simp only [enlargeId, isoOfSheafEq_inv]

lemma enlargeIso_hom_comp {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (enlargeIso σ h₂ ((enlarge σ h₁).obj E)).hom = (enlargeIso σ (h₂.trans h₁) E).hom := by
  simp only [enlargeIso_hom_eq_restrictOpenHom, enlarge_obj_iso_hom]
  exact FiniteLocallyFreeSheaf.restrictOpenHom_trans h₁ h₂ E.iso.hom

/-- Composing two divisor enlargements is naturally isomorphic to enlarging directly along the
composite inclusion. -/
def enlargeComp {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl) :
    enlarge σ h₁ ⋙ enlarge σ h₂ ≅ enlarge σ (h₂.trans h₁) :=
  isoOfSheafEq (fun E ↦ by simp only [Functor.comp_obj, enlarge_obj_sheaf])
    (fun E ↦ by
        have hc := enlargeIso_hom_comp σ h₁ h₂ E
        dsimp only [Functor.comp_obj]
        rw [enlarge_obj_iso, enlarge_obj_iso, hc]
        exact eq_conj_eqToHom _)
    (fun _ _ f ↦ by
      simp only [Functor.comp_map, enlarge_map_hom]
      exact (Category.comp_id f.hom.hom).trans (Category.id_comp _).symm)

@[simp] lemma enlargeComp_hom_app_hom_hom {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    ((enlargeComp σ h₁ h₂).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf]) := by
  simp only [enlargeComp, isoOfSheafEq_hom]

@[simp] lemma enlargeComp_inv_app_hom_hom {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    ((enlargeComp σ h₁ h₂).inv.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf]) := by
  simp only [enlargeComp, isoOfSheafEq_inv]

/-- Ideal sheaves with the same open complement define equivalent categories of relative
difference connections via enlargement in both directions. The unit and counit act on the
underlying sheaves by transport along identity equalities. -/
def enlargeEquivOfComplEq {I J : X.IdealSheafData} (h : I.support.compl = J.support.compl) :
    RelativeDifferenceConnection σ I ≌ RelativeDifferenceConnection σ J where
  functor := enlarge σ h.ge
  inverse := enlarge σ h.le
  unitIso := (enlargeId σ I).symm ≪≫ (enlargeComp σ h.ge h.le).symm
  counitIso := enlargeComp σ h.le h.ge ≪≫ enlargeId σ J
  functor_unitIso_comp E := hom_ext <| by
    simp only [Functor.comp_obj, Functor.id_obj, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
      enlarge_map_hom, enlargeId_inv_app_hom_hom, enlargeComp_inv_app_hom_hom,
      enlargeComp_hom_app_hom_hom, enlargeId_hom_app_hom_hom, eqToHom_trans]
    -- The inserter identity projects definitionally to the identity of the sheaf.
    rfl

@[simp] lemma enlargeEquivOfComplEq_functor {I J : X.IdealSheafData}
    (h : I.support.compl = J.support.compl) :
    (enlargeEquivOfComplEq σ h).functor = enlarge σ h.ge := (rfl)

@[simp] lemma enlargeEquivOfComplEq_inverse {I J : X.IdealSheafData}
    (h : I.support.compl = J.support.compl) :
    (enlargeEquivOfComplEq σ h).inverse = enlarge σ h.le := (rfl)

@[simp] lemma enlargeEquivOfComplEq_unitIso_hom_app_hom_hom {I J : X.IdealSheafData}
    (h : I.support.compl = J.support.compl) (E : RelativeDifferenceConnection σ I) :
    ((enlargeEquivOfComplEq σ h).unitIso.hom.app E).hom.hom =
      eqToHom (by simp only [enlargeEquivOfComplEq_functor, enlargeEquivOfComplEq_inverse,
        Functor.id_obj, Functor.comp_obj, enlarge_obj_sheaf]) := by
  simp only [enlargeEquivOfComplEq, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    enlargeId_inv_app_hom_hom, enlargeComp_inv_app_hom_hom, eqToHom_trans]

@[simp] lemma enlargeEquivOfComplEq_unitIso_inv_app_hom_hom {I J : X.IdealSheafData}
    (h : I.support.compl = J.support.compl) (E : RelativeDifferenceConnection σ I) :
    ((enlargeEquivOfComplEq σ h).unitIso.inv.app E).hom.hom =
      eqToHom (by simp only [enlargeEquivOfComplEq_functor, enlargeEquivOfComplEq_inverse,
        Functor.id_obj, Functor.comp_obj, enlarge_obj_sheaf]) := by
  simp only [enlargeEquivOfComplEq, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    enlargeComp_hom_app_hom_hom, enlargeId_hom_app_hom_hom, eqToHom_trans]

@[simp] lemma enlargeEquivOfComplEq_counitIso_hom_app_hom_hom {I J : X.IdealSheafData}
    (h : I.support.compl = J.support.compl) (E : RelativeDifferenceConnection σ J) :
    ((enlargeEquivOfComplEq σ h).counitIso.hom.app E).hom.hom =
      eqToHom (by simp only [enlargeEquivOfComplEq_functor, enlargeEquivOfComplEq_inverse,
        Functor.id_obj, Functor.comp_obj, enlarge_obj_sheaf]) := by
  simp only [enlargeEquivOfComplEq, Iso.trans_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    enlargeComp_hom_app_hom_hom, enlargeId_hom_app_hom_hom, eqToHom_trans]

@[simp] lemma enlargeEquivOfComplEq_counitIso_inv_app_hom_hom {I J : X.IdealSheafData}
    (h : I.support.compl = J.support.compl) (E : RelativeDifferenceConnection σ J) :
    ((enlargeEquivOfComplEq σ h).counitIso.inv.app E).hom.hom =
      eqToHom (by simp only [enlargeEquivOfComplEq_functor, enlargeEquivOfComplEq_inverse,
        Functor.id_obj, Functor.comp_obj, enlarge_obj_sheaf]) := by
  simp only [enlargeEquivOfComplEq, Iso.trans_inv, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    enlargeId_inv_app_hom_hom, enlargeComp_inv_app_hom_hom, eqToHom_trans]

end Enlargement

section PullbackCoherence

private lemma enlargePullbackIso_hom_eq {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl)
    (hle' : (I'.comap h).support.compl ≤ (I.comap h).support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (pullbackIso h hcomm I' ((enlarge σ hle).obj E)).hom =
      (enlargeIso σ' hle' ((pullback h hcomm I).obj E)).hom := by
  simp only [pullbackIso_hom_eq_pullbackOpenHom, enlarge_obj_iso_hom, pullback_obj_iso_hom,
    enlargeIso_hom_eq_restrictOpenHom]
  dsimp only [enlarge, pullback, mk_sheaf]
  simp only [
    FiniteLocallyFreeSheaf.restrictOpenHom_comp, FiniteLocallyFreeSheaf.restrictOpenHom_map,
    FiniteLocallyFreeSheaf.restrictOpenHom_pullbackOpenHom,
    FiniteLocallyFreeSheaf.pullbackOpenHom_restrictOpenHom]

/-- Divisor enlargement commutes up to canonical natural isomorphism with equivariant pullback. -/
def enlargePullbackIso {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl) :
    enlarge σ hle ⋙ pullback h hcomm I' ≅
      pullback h hcomm I ⋙ enlarge σ' (Scheme.IdealSheafData.compl_support_comap_mono hle h) :=
  isoOfSheafEq (fun E ↦ by simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf])
    (fun E ↦ by
        have hc := enlargePullbackIso_hom_eq h hcomm hle
          (Scheme.IdealSheafData.compl_support_comap_mono hle h) E
        dsimp only [Functor.comp_obj]
        rw [pullback_obj_iso, enlarge_obj_iso, hc]
        exact eq_conj_eqToHom _)
    (fun _ _ f ↦ by
      simp only [Functor.comp_map, enlarge_map_hom, pullback_map_hom]
      exact (Category.comp_id ((FiniteLocallyFreeSheaf.pullback h).map f.hom.hom)).trans
        (Category.id_comp _).symm)

@[simp] lemma enlargePullbackIso_hom_app_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    ((enlargePullbackIso h hcomm hle).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) := by
  simp only [enlargePullbackIso, isoOfSheafEq_hom]

@[simp] lemma enlargePullbackIso_inv_app_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    ((enlargePullbackIso h hcomm hle).inv.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) := by
  simp only [enlargePullbackIso, isoOfSheafEq_inv]

/-- Pullbacks along equal equivariant morphisms are naturally isomorphic, after identifying the
pulled-back pole complements. -/
def pullbackCongr {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} {h₁ h₂ : X' ⟶ X}
    (heq : h₁ = h₂) (hc₁ : h₁ ≫ σ = σ' ≫ h₁) (hc₂ : h₂ ≫ σ = σ' ≫ h₂)
    (I : X.IdealSheafData) :
    pullback h₁ hc₁ I ⋙ enlarge σ' (by rw [heq]) ≅ pullback h₂ hc₂ I := by
  subst heq
  exact Functor.isoWhiskerLeft (pullback h₁ hc₁ I) (enlargeId σ' (I.comap h₁)) ≪≫
    Functor.rightUnitor _

@[simp] lemma pullbackCongr_hom_app_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    {h₁ h₂ : X' ⟶ X} (heq : h₁ = h₂) (hc₁ : h₁ ≫ σ = σ' ≫ h₁) (hc₂ : h₂ ≫ σ = σ' ≫ h₂)
    (I : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :
    ((pullbackCongr heq hc₁ hc₂ I).hom.app E).hom.hom =
      eqToHom (by
        subst heq; simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) := by
  subst heq
  simp only [pullbackCongr, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, ObjectProperty.FullSubcategory.comp_hom,
    Inserter.comp_hom, enlargeId_hom_app_hom_hom]
  exact Category.comp_id _

@[simp] lemma pullbackCongr_inv_app_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    {h₁ h₂ : X' ⟶ X} (heq : h₁ = h₂) (hc₁ : h₁ ≫ σ = σ' ≫ h₁) (hc₂ : h₂ ≫ σ = σ' ≫ h₂)
    (I : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :
    ((pullbackCongr heq hc₁ hc₂ I).inv.app E).hom.hom =
      eqToHom (by
        subst heq; simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) := by
  subst heq
  simp only [pullbackCongr, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, ObjectProperty.FullSubcategory.comp_hom,
    Inserter.comp_hom, enlargeId_inv_app_hom_hom]
  exact Category.id_comp _

private lemma pullbackId_hom_eq {X : Scheme.{u}} (σ : X ⟶ X) (I : X.IdealSheafData)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 X) (E : RelativeDifferenceConnection σ I) :
    (enlargeIso σ (by rw [Scheme.IdealSheafData.comap_id])
        ((pullback (𝟙 X) hcomm I).obj E)).hom =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullbackId X).hom.app E.sheaf) ≫
        E.iso.hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ).map
            ((FiniteLocallyFreeSheaf.pullbackId X).inv.app E.sheaf)) := by
  simp only [enlargeIso_hom_eq_restrictOpenHom, pullback_obj_iso_hom]
  dsimp only [pullback, mk_sheaf]
  simp only [
    FiniteLocallyFreeSheaf.restrictOpenHom_comp,
    FiniteLocallyFreeSheaf.restrictOpenHom_pullbackOpenHom,
    FiniteLocallyFreeSheaf.pullbackOpenHom_id_base, FiniteLocallyFreeSheaf.restrictOpenHom_map,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_id_inv_app σ hcomm, Functor.map_comp,
    Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.id_obj,
    CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Pulling back along the identity endomorphism of `X` is naturally isomorphic to the identity
functor on relative difference connections. -/
def pullbackId {X : Scheme.{u}} (σ : X ⟶ X) (I : X.IdealSheafData)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 X := by simp) :
    pullback (𝟙 X) hcomm I ⋙
        enlarge σ (by rw [Scheme.IdealSheafData.comap_id]) ≅
      𝟭 (RelativeDifferenceConnection σ I) :=
  NatIso.ofComponents
    (fun E ↦ isoMk
      (eqToIso (by simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) ≪≫
        (FiniteLocallyFreeSheaf.pullbackId X).app E.sheaf)
      (pullback_hom_comm_of_eq (by
        have h1 : ((pullback (𝟙 X) hcomm I ⋙
              enlarge σ (by rw [Scheme.IdealSheafData.comap_id])).obj E).iso.hom =
            (enlargeIso σ (by rw [Scheme.IdealSheafData.comap_id])
              ((pullback (𝟙 X) hcomm I).obj E)).hom := by
          dsimp only [Functor.comp_obj]; rw [enlarge_obj_iso]
        refine h1.trans ((pullbackId_hom_eq σ I hcomm E).trans ?_)
        simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Iso.app_hom,
          Iso.app_inv, Functor.id_obj]
        -- The two sides of the transport are written with different functor objects,
        -- so syntactic matching on eqToHom_refl misses the reflexive sheaf equality.
        erw [eqToHom_refl, Category.id_comp, Category.comp_id]
        -- The implicit sheaf arguments agree after reducing the composite functor object.
        rfl)))
    (fun f ↦ comp_isoMk_hom _ _ _ _ _ _ (by
      have h := (FiniteLocallyFreeSheaf.pullbackId X).hom.naturality f.hom.hom
      dsimp only [Functor.comp_obj, enlarge, pullback, Functor.comp_map, enlarge_map_hom,
        pullback_map_hom, Functor.id_obj, Functor.id_map] at h ⊢
      simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
      -- The sheaf of the enlarged pullback reduces to the target of this transport.
      change _ ≫ 𝟙 _ ≫ _ = 𝟙 _ ≫ _ ≫ _
      rw [Category.id_comp, Category.id_comp]
      exact h))

@[simp] lemma pullbackId_hom_app_hom_hom {X : Scheme.{u}} (σ : X ⟶ X) (I : X.IdealSheafData)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 X) (E : RelativeDifferenceConnection σ I) :
    ((pullbackId σ I hcomm).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) ≫
        (FiniteLocallyFreeSheaf.pullbackId X).hom.app E.sheaf := by
  dsimp only [pullbackId, NatIso.ofComponents_hom_app]
  exact isoMk_hom_hom_hom _ _

@[simp] lemma pullbackId_inv_app_hom_hom {X : Scheme.{u}} (σ : X ⟶ X) (I : X.IdealSheafData)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 X) (E : RelativeDifferenceConnection σ I) :
    ((pullbackId σ I hcomm).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackId X).inv.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) := by
  dsimp only [pullbackId, NatIso.ofComponents_inv_app]
  exact isoMk_inv_hom_hom _ _

end PullbackCoherence

section Composition

open FiniteLocallyFreeSheaf
open Scheme.Opens (ι)

/-- Restricting the two equivariant pullbacks to a smaller open and applying the composition
comparison agrees with equivariant pullback along the composite. -/
private theorem restrictOpenHom_pullbackOpenHom_equivariant_comp {X Y Z : Scheme.{u}}
    {p : Y ⟶ X} {q : Z ⟶ Y} {σ : X ⟶ X} {τ : Y ⟶ Y} {ρ : Z ⟶ Z}
    (sq : CommSq τ p p σ) (sq' : CommSq ρ q q τ)
    {U : X.Opens} {E : FiniteLocallyFreeSheaf X} {V : Y.Opens} {W W' : Z.Opens}
    (hp : V ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ V) (hle : W' ≤ W)
    (f : (FiniteLocallyFreeSheaf.pullback (ι U)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (ι U)).obj ((FiniteLocallyFreeSheaf.pullback σ).obj E)) :
    restrictOpenHom hle
        (pullbackOpenHom q hq
          (pullbackOpenHom p hp f ≫
            (FiniteLocallyFreeSheaf.pullback (ι V)).map ((pullbackCompIsoOfCommSq sq).inv.app E)) ≫
          (FiniteLocallyFreeSheaf.pullback (ι W)).map
            ((pullbackCompIsoOfCommSq sq').inv.app ((FiniteLocallyFreeSheaf.pullback p).obj E))) ≫
      (FiniteLocallyFreeSheaf.pullback (ι W')).map
        ((FiniteLocallyFreeSheaf.pullback ρ).map
          ((FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E)) =
    (FiniteLocallyFreeSheaf.pullback (ι W')).map
        ((FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E) ≫
      pullbackOpenHom (q ≫ p) ((hle.trans hq).trans (Set.preimage_mono hp)) f ≫
      (FiniteLocallyFreeSheaf.pullback (ι W')).map
        ((pullbackCompIsoOfCommSq (sq'.vert_comp sq)).inv.app E) := by
  simp only [pullbackOpenHom_comp, pullbackOpenHom_map, restrictOpenHom_comp,
    restrictOpenHom_map, restrictOpenHom_pullbackOpenHom, Category.assoc]
  have hcomparison := congrArg ((FiniteLocallyFreeSheaf.pullback (ι W')).map)
    (pullbackCompIsoOfCommSq_vert_comp_inv_app sq' sq E)
  simp only [Functor.map_comp] at hcomparison
  rw [hcomparison, reassoc_of% (pullbackOpenHom_comp_base p q hp (hle.trans hq) f)]

variable {X X' X'' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} {σ'' : X'' ⟶ X''}
  (p : X' ⟶ X) (q : X'' ⟶ X') (hp : p ≫ σ = σ' ≫ p) (hq : q ≫ σ' = σ'' ≫ q)
  (I : X.IdealSheafData)

private lemma pullbackComp_horizontal (E : RelativeDifferenceConnection σ I) :
    let A := (RelativeDifferenceConnection.pullback q hq _).obj
      ((RelativeDifferenceConnection.pullback p hp I).obj E)
    let B := (RelativeDifferenceConnection.pullback (q ≫ p)
      ((CommSq.mk hq.symm).vert_comp (CommSq.mk hp.symm)).w.symm I).obj E
    let U := FiniteLocallyFreeSheaf.pullback (ι (I.comap (q ≫ p)).support.compl)
    let f := (FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E.sheaf
    ((enlarge (I := (I.comap p).comap q) (I' := I.comap (q ≫ p)) σ''
        (by rw [Scheme.IdealSheafData.comap_comp])).obj A).iso.hom ≫
        U.map ((FiniteLocallyFreeSheaf.pullback σ'').map f) = U.map f ≫ B.iso.hom := by
  dsimp only
  simp only [enlarge_obj_iso_hom, pullback_obj_iso_hom]
  dsimp only [RelativeDifferenceConnection.enlarge, RelativeDifferenceConnection.pullback, mk_sheaf]
  exact restrictOpenHom_pullbackOpenHom_equivariant_comp
    (CommSq.mk hp.symm) (CommSq.mk hq.symm) _ _ _ E.iso.hom

/-- Two equivariant pullbacks identify naturally with pullback along the composite. -/
def pullbackComp :
    RelativeDifferenceConnection.pullback p hp I ⋙
      RelativeDifferenceConnection.pullback q hq _ ⋙
        enlarge σ'' (by rw [Scheme.IdealSheafData.comap_comp]) ≅
    RelativeDifferenceConnection.pullback (q ≫ p)
      ((CommSq.mk hq.symm).vert_comp (CommSq.mk hp.symm)).w.symm I :=
  NatIso.ofComponents (fun E ↦ isoMk ((FiniteLocallyFreeSheaf.pullbackComp q p).app E.sheaf)
    (pullbackComp_horizontal p q hp hq I E)) fun f ↦
      comp_isoMk_hom _ _ _ _ _ _
        ((FiniteLocallyFreeSheaf.pullbackComp q p).hom.naturality f.hom.hom)

@[simp] lemma pullbackComp_hom_app_hom_hom (E : RelativeDifferenceConnection σ I) :
    ((RelativeDifferenceConnection.pullbackComp p q hp hq I).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E.sheaf := by
  dsimp only [pullbackComp, NatIso.ofComponents_hom_app]
  exact isoMk_hom_hom_hom _ _

@[simp] lemma pullbackComp_inv_app_hom_hom (E : RelativeDifferenceConnection σ I) :
    ((RelativeDifferenceConnection.pullbackComp p q hp hq I).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackComp q p).inv.app E.sheaf := by
  dsimp only [pullbackComp, NatIso.ofComponents_inv_app]
  exact isoMk_inv_hom_hom _ _

end Composition

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
