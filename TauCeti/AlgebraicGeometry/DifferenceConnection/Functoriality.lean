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
  equivalence of categories; `enlargeMulSelfEquiv` and `enlargePowEquiv` specialize this to
  `I * I` and `I ^ n` (`n ≠ 0`), reflecting that thickening a pole divisor does not change the
  localization away from its support.
* `enlargePullbackIso` commutes divisor enlargement with equivariant pullback.
* `pullbackCongr` and `pullbackId` give the congruence and identity comparisons for equivariant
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

private lemma enlargeIso_hom_hom {X : Scheme.{u}} {σ : X ⟶ X} {I' I : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    (enlargeIso σ h E).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Scheme.Opens.ι I'.support.compl) E.sheaf) ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj E.sheaf.obj)
          (X.homOfLE_ι h).symm) ≫
        (Scheme.Modules.pullbackComp (X.homOfLE h) (Scheme.Opens.ι I.support.compl)).inv.app
          E.sheaf.obj ≫
        (Scheme.Modules.pullback (X.homOfLE h)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
              (Scheme.Opens.ι I.support.compl) E.sheaf).symm ≫
            E.iso.hom.hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
              (Scheme.Opens.ι I.support.compl) ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))) ≫
        (Scheme.Modules.pullbackComp (X.homOfLE h) (Scheme.Opens.ι I.support.compl)).hom.app
          ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
            ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj) (X.homOfLE_ι h)) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Scheme.Opens.ι I'.support.compl)
          ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)).symm := by
  simp only [enlargeIso_hom, ObjectProperty.FullSubcategory.comp_hom,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Iso.trans_inv, Iso.symm_inv,
    FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, eqToIso.hom, eqToIso.inv, eqToHom_app,
    ObjectProperty.eqToHom_hom, Category.assoc, eqToHom_trans_assoc]
  rw [show (Scheme.Modules.pullback (X.homOfLE h)).map
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          (Scheme.Opens.ι I.support.compl) E.sheaf).symm ≫ E.iso.hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          (Scheme.Opens.ι I.support.compl) ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))) =
      eqToHom (congrArg (Scheme.Modules.pullback (X.homOfLE h)).obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj
            (Scheme.Opens.ι I.support.compl) E.sheaf).symm) ≫
        (Scheme.Modules.pullback (X.homOfLE h)).map E.iso.hom.hom ≫
        eqToHom (congrArg (Scheme.Modules.pullback (X.homOfLE h)).obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj
            (Scheme.Opens.ι I.support.compl) ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))) by
    simp only [Functor.map_comp, eqToHom_map]]
  simp only [Category.assoc, eqToHom_trans]

private lemma pullbackIso_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    let hU := h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le
    (pullbackIso h hcomm I E).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Scheme.Opens.ι (I.comap h).support.compl)
          ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf)) ≫
        (Scheme.Modules.pullback (Scheme.Opens.ι (I.comap h).support.compl)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h E.sheaf)) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq
          ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).inv.app E.sheaf.obj ≫
        (Scheme.Modules.pullback hU).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
              (Scheme.Opens.ι I.support.compl) E.sheaf).symm ≫
            E.iso.hom.hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
              (Scheme.Opens.ι I.support.compl) ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq
          ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).hom.app
          ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj ≫
        (Scheme.Modules.pullback (Scheme.Opens.ι (I.comap h).support.compl)).map
          ((Scheme.Modules.pullback h).map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf)) ≫
            (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app E.sheaf.obj ≫
            (Scheme.Modules.pullback σ').map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h E.sheaf).symm) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ'
              ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf)).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Scheme.Opens.ι (I.comap h).support.compl)
          ((FiniteLocallyFreeSheaf.pullback σ').obj
            ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf))).symm := by
  intro hU
  simp only [pullbackIso_hom, ObjectProperty.FullSubcategory.comp_hom,
    Iso.symm_hom, Iso.symm_inv, FiniteLocallyFreeSheaf.pullback_map_hom,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_hom_app_hom,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_inv_app_hom,
    Category.assoc, eqToHom_trans_assoc, Functor.map_comp, eqToHom_map]
  simp only [eqToHom_trans]
  rfl

section Enlargement

variable {X : Scheme.{u}} (σ : X ⟶ X)

@[simp] lemma enlargeIso_hom_eq_self (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    (enlargeIso σ (le_refl I.support.compl) E).hom = E.iso.hom := by
  apply ObjectProperty.hom_ext
  rw [enlargeIso_hom_hom]
  rw [← cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Opens.ι I.support.compl) E.sheaf).symm),
    ← cancel_mono (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Opens.ι I.support.compl) ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)))]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact Scheme.Modules.pullbackComp_conjugate_id
    (Scheme.Opens.ι I.support.compl) (X.homOfLE (le_refl I.support.compl))
      (Scheme.homOfLE_rfl X I.support.compl) (X.homOfLE_ι (le_refl I.support.compl)) _

/-- Enlarging along the identity inclusion of pole complements is naturally isomorphic to the
identity functor. -/
def enlargeId (I : X.IdealSheafData) :
    enlarge σ (le_refl I.support.compl) ≅ 𝟭 (RelativeDifferenceConnection σ I) :=
  NatIso.ofComponents
    (fun E ↦ isoMk (eqToIso (enlarge_obj_sheaf σ (le_refl I.support.compl) E))
      (hom_comm_of_iso_hom_eq (enlarge_obj_sheaf σ (le_refl I.support.compl) E) <| by
        have hs := enlargeIso_hom_eq_self σ I E
        rw [enlarge_obj_iso, hs]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm))
    (fun f ↦ comp_isoMk_hom _ _ _ _ _ _ (by
      simp only [eqToIso.hom, enlarge_map_hom, Functor.id_map]
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

@[simp] lemma enlargeId_hom_app_hom_hom (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    ((enlargeId σ I).hom.app E).hom.hom =
      eqToHom (enlarge_obj_sheaf σ (le_refl I.support.compl) E) := by
  dsimp only [enlargeId, NatIso.ofComponents_hom_app]
  exact isoMk_hom_hom_hom _ _

@[simp] lemma enlargeId_inv_app_hom_hom (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    ((enlargeId σ I).inv.app E).hom.hom =
      eqToHom (enlarge_obj_sheaf σ (le_refl I.support.compl) E).symm := by
  dsimp only [enlargeId, NatIso.ofComponents_inv_app]
  exact isoMk_inv_hom_hom _ _

@[simp] lemma enlargeIso_hom_comp {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (enlargeIso σ h₂ ((enlarge σ h₁).obj E)).hom = (enlargeIso σ (h₂.trans h₁) E).hom := by
  apply ObjectProperty.hom_ext
  have hj := X.homOfLE_homOfLE h₂ h₁
  dsimp only [enlarge]
  rw [enlargeIso_hom_hom h₂ (mk E.sheaf (enlargeIso σ h₁ E)), enlargeIso_hom_hom (h₂.trans h₁) E]
  simp only [mk_iso]
  rw [enlargeIso_hom_hom h₁ E]
  rw [← cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Opens.ι I''.support.compl) E.sheaf).symm),
    ← cancel_mono (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Opens.ι I''.support.compl) ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)))]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact Scheme.Modules.pullbackComp_conjugate_comp
    (Scheme.Opens.ι I.support.compl) (Scheme.Opens.ι I'.support.compl)
      (Scheme.Opens.ι I''.support.compl) (X.homOfLE h₁) (X.homOfLE h₂) (X.homOfLE (h₂.trans h₁))
      (X.homOfLE_ι h₁) (X.homOfLE_ι h₂) hj (X.homOfLE_ι (h₂.trans h₁)) _

/-- Composing two divisor enlargements is naturally isomorphic to enlarging directly along the
composite inclusion. -/
def enlargeComp {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl) :
    enlarge σ h₁ ⋙ enlarge σ h₂ ≅ enlarge σ (h₂.trans h₁) :=
  NatIso.ofComponents
    (fun E ↦ isoMk (eqToIso (by simp only [Functor.comp_obj, enlarge_obj_sheaf]))
      (hom_comm_of_iso_hom_eq (by simp only [Functor.comp_obj, enlarge_obj_sheaf]) <| by
        have hc := enlargeIso_hom_comp σ h₁ h₂ E
        dsimp only [Functor.comp_obj]
        rw [enlarge_obj_iso, enlarge_obj_iso, hc]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm))
    (fun f ↦ comp_isoMk_hom _ _ _ _ _ _ (by
      simp only [eqToIso.hom, Functor.comp_map, enlarge_map_hom]
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

@[simp] lemma enlargeComp_hom_app_hom_hom {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    ((enlargeComp σ h₁ h₂).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf]) := by
  dsimp only [enlargeComp, NatIso.ofComponents_hom_app]
  exact isoMk_hom_hom_hom _ _

@[simp] lemma enlargeComp_inv_app_hom_hom {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    ((enlargeComp σ h₁ h₂).inv.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf]) := by
  dsimp only [enlargeComp, NatIso.ofComponents_inv_app]
  exact isoMk_inv_hom_hom _ _

/-- Ideal sheaves with the same open complement define equivalent categories of relative
difference connections via enlargement in both directions. Exposed so `unitIso` and `counitIso`
projection lemmas reduce cleanly. -/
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

/-- Doubling the pole ideal sheaf (`I * I`, corresponding to `2D`) yields an equivalent category
of relative difference connections. -/
def enlargeMulSelfEquiv (I : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ≌ RelativeDifferenceConnection σ (I * I) :=
  enlargeEquivOfComplEq σ (by rw [Scheme.IdealSheafData.compl_support_mul, inf_idem])

/-- Raising the pole ideal sheaf to any positive power yields an equivalent category of relative
difference connections. -/
def enlargePowEquiv (I : X.IdealSheafData) (n : ℕ) (hn : n ≠ 0) :
    RelativeDifferenceConnection σ I ≌ RelativeDifferenceConnection σ (I ^ n) :=
  enlargeEquivOfComplEq σ (by rw [I.support_pow n hn])

@[simp] theorem enlargePowEquiv_eq (I : X.IdealSheafData) (n : ℕ) (hn : n ≠ 0) :
    enlargePowEquiv σ I n hn =
      enlargeEquivOfComplEq σ (by rw [I.support_pow n hn]) := (rfl)

@[simp] theorem enlargeMulSelfEquiv_eq (I : X.IdealSheafData) :
    enlargeMulSelfEquiv σ I =
      enlargeEquivOfComplEq σ (by rw [Scheme.IdealSheafData.compl_support_mul, inf_idem]) :=
  (rfl)

end Enlargement

section PullbackCoherence

private lemma enlarge_pullbackIso_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I : X.IdealSheafData} {J : X'.IdealSheafData}
    (hle : J.support.compl ≤ (I.comap h).support.compl) (E : RelativeDifferenceConnection σ I) :
    let hU := Scheme.Hom.resLE h I.support.compl (I.comap h).support.compl
      (I.compl_support_comap h).le
    (enlargeIso σ' hle ((pullback h hcomm I).obj E)).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Scheme.Opens.ι J.support.compl)
          ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf)) ≫
        (Scheme.Modules.pullback (Scheme.Opens.ι J.support.compl)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h E.sheaf)) ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
            ((Scheme.Modules.pullback h).obj E.sheaf.obj)) (X'.homOfLE_ι hle).symm) ≫
        (Scheme.Modules.pullbackComp (X'.homOfLE hle)
            (Scheme.Opens.ι (I.comap h).support.compl)).inv.app
          ((Scheme.Modules.pullback h).obj E.sheaf.obj) ≫
        (Scheme.Modules.pullback (X'.homOfLE hle)).map
          ((Scheme.Modules.pullbackCompIsoOfCommSq
              ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).inv.app E.sheaf.obj ≫
            (Scheme.Modules.pullback hU).map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
                  (Scheme.Opens.ι I.support.compl) E.sheaf).symm ≫
                E.iso.hom.hom ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
                  (Scheme.Opens.ι I.support.compl)
                  ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))) ≫
            (Scheme.Modules.pullbackCompIsoOfCommSq
              ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).hom.app
              ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj) ≫
        (Scheme.Modules.pullbackComp (X'.homOfLE hle)
            (Scheme.Opens.ι (I.comap h).support.compl)).hom.app
          ((Scheme.Modules.pullback h).obj
            ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj) ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
            ((Scheme.Modules.pullback h).obj
              ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj)) (X'.homOfLE_ι hle)) ≫
        (Scheme.Modules.pullback (Scheme.Opens.ι J.support.compl)).map
          ((Scheme.Modules.pullback h).map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf)) ≫
            (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app E.sheaf.obj ≫
            (Scheme.Modules.pullback σ').map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h E.sheaf).symm) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ'
              ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf)).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Scheme.Opens.ι J.support.compl)
          ((FiniteLocallyFreeSheaf.pullback σ').obj
            ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf))).symm := by
  intro hU
  dsimp only [pullback]
  rw [enlargeIso_hom_hom hle (mk _ (pullbackIso h hcomm I E)), mk_iso,
    pullbackIso_hom_hom h hcomm I E]
  have hnat_l := (Scheme.Modules.pullbackComp (X'.homOfLE hle)
    (Scheme.Opens.ι (I.comap h).support.compl)).inv.naturality
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h E.sheaf))
  have hnat_r := (Scheme.Modules.pullbackComp (X'.homOfLE hle)
    (Scheme.Opens.ι (I.comap h).support.compl)).hom.naturality
    ((Scheme.Modules.pullback h).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf)) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app E.sheaf.obj ≫
      (Scheme.Modules.pullback σ').map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h E.sheaf).symm) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ'
        ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf)).symm)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_l hnat_r
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc] at hnat_r ⊢
  rw [← reassoc_of% hnat_l]
  simp only [eqToHom_map, eqToHom_trans_assoc] at hnat_r ⊢
  rw [reassoc_of% hnat_r]
  simp only [eqToHom_trans_assoc]
  rw [Functor.congr_hom (congrArg Scheme.Modules.pullback (X'.homOfLE_ι hle))
    ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app E.sheaf.obj)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

private lemma enlargePullbackIso_core {X X' : Scheme.{u}} {σ : X ⟶ X}
    (h : X' ⟶ X) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl)
    (hle' : (I'.comap h).support.compl ≤ (I.comap h).support.compl)
    (E : RelativeDifferenceConnection σ I) :
    let hU := Scheme.Hom.resLE h I.support.compl (I.comap h).support.compl
      (I.compl_support_comap h).le
    let hU' := Scheme.Hom.resLE h I'.support.compl (I'.comap h).support.compl
      (I'.compl_support_comap h).le
    let φ := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Opens.ι I.support.compl) E.sheaf).symm ≫ E.iso.hom.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Opens.ι I.support.compl) ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))
    (Scheme.Modules.pullbackCompIsoOfCommSq
        ⟨Scheme.Hom.resLE_comp_ι h (I'.compl_support_comap h).le⟩).inv.app E.sheaf.obj ≫
      (Scheme.Modules.pullback hU').map
        (eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj E.sheaf.obj)
            (X.homOfLE_ι hle).symm) ≫
          (Scheme.Modules.pullbackComp (X.homOfLE hle) (Scheme.Opens.ι I.support.compl)).inv.app
            E.sheaf.obj ≫
          (Scheme.Modules.pullback (X.homOfLE hle)).map φ ≫
          (Scheme.Modules.pullbackComp (X.homOfLE hle) (Scheme.Opens.ι I.support.compl)).hom.app
            ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj ≫
          eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
              ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj) (X.homOfLE_ι hle))) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq
        ⟨Scheme.Hom.resLE_comp_ι h (I'.compl_support_comap h).le⟩).hom.app
        ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj =
    eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
          ((Scheme.Modules.pullback h).obj E.sheaf.obj)) (X'.homOfLE_ι hle').symm) ≫
      (Scheme.Modules.pullbackComp (X'.homOfLE hle')
          (Scheme.Opens.ι (I.comap h).support.compl)).inv.app
        ((Scheme.Modules.pullback h).obj E.sheaf.obj) ≫
      (Scheme.Modules.pullback (X'.homOfLE hle')).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq
            ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).inv.app E.sheaf.obj ≫
          (Scheme.Modules.pullback hU).map φ ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq
            ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).hom.app
            ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj) ≫
      (Scheme.Modules.pullbackComp (X'.homOfLE hle')
          (Scheme.Opens.ι (I.comap h).support.compl)).hom.app
        ((Scheme.Modules.pullback h).obj ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj) ≫
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
          ((Scheme.Modules.pullback h).obj ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj))
        (X'.homOfLE_ι hle')) := by
  intro hU hU' φ
  have hsq : X'.homOfLE hle' ≫ hU = hU' ≫ X.homOfLE hle := by
    dsimp only [hU, hU']
    rw [Scheme.Hom.map_resLE, Scheme.Hom.resLE_map]
  exact Scheme.Modules.pullbackCompIsoOfCommSq_conjugate_paste h
    (X.homOfLE_ι hle) (X'.homOfLE_ι hle') ⟨hsq⟩
      ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩
      ⟨Scheme.Hom.resLE_comp_ι h (I'.compl_support_comap h).le⟩ φ

private lemma enlargePullbackIso_hom_eq {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl)
    (hle' : (I'.comap h).support.compl ≤ (I.comap h).support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (pullbackIso h hcomm I' ((enlarge σ hle).obj E)).hom =
      (enlargeIso σ' hle' ((pullback h hcomm I).obj E)).hom := by
  apply ObjectProperty.hom_ext
  dsimp only [enlarge]
  rw [pullbackIso_hom_hom h hcomm I' (mk E.sheaf (enlargeIso σ hle E)), mk_iso,
    enlargeIso_hom_hom hle E, enlarge_pullbackIso_hom_hom h hcomm hle' E]
  have hcore := enlargePullbackIso_core h hle hle' E
  dsimp only at hcore
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [reassoc_of% hcore]

/-- Divisor enlargement commutes up to canonical natural isomorphism with equivariant pullback. -/
def enlargePullbackIso {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl) :
    enlarge σ hle ⋙ pullback h hcomm I' ≅
      pullback h hcomm I ⋙ enlarge σ' (by
        rw [Scheme.IdealSheafData.compl_support_comap, Scheme.IdealSheafData.compl_support_comap]
        exact fun _ hx ↦ hle hx) :=
  NatIso.ofComponents
    (fun E ↦ isoMk (eqToIso (by
        simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]))
      (hom_comm_of_iso_hom_eq (by
          simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) <| by
        have hc := enlargePullbackIso_hom_eq h hcomm hle
          (by
            rw [Scheme.IdealSheafData.compl_support_comap,
              Scheme.IdealSheafData.compl_support_comap]
            exact fun _ hx ↦ hle hx) E
        dsimp only [Functor.comp_obj]
        rw [pullback_obj_iso, enlarge_obj_iso, hc]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm))
    (fun f ↦ comp_isoMk_hom _ _ _ _ _ _ (by
      simp only [eqToIso.hom, Functor.comp_map, enlarge_map_hom, pullback_map_hom]
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

@[simp] lemma enlargePullbackIso_hom_app_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    ((enlargePullbackIso h hcomm hle).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) := by
  dsimp only [enlargePullbackIso, NatIso.ofComponents_hom_app]
  exact isoMk_hom_hom_hom _ _

@[simp] lemma enlargePullbackIso_inv_app_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    ((enlargePullbackIso h hcomm hle).inv.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf, pullback_obj_sheaf]) := by
  dsimp only [enlargePullbackIso, NatIso.ofComponents_inv_app]
  exact isoMk_inv_hom_hom _ _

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

private lemma pullbackId_core {X : Scheme.{u}} (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    let hle : I.support.compl ≤ (I.comap (𝟙 X)).support.compl := by
      rw [Scheme.IdealSheafData.comap_id]
    let j := X.homOfLE hle
    let idU := Scheme.Hom.resLE (𝟙 X) I.support.compl (I.comap (𝟙 X)).support.compl
      (I.compl_support_comap (𝟙 X)).le
    let φ := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Opens.ι I.support.compl) E.sheaf).symm ≫ E.iso.hom.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Opens.ι I.support.compl) ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))
    eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
          ((Scheme.Modules.pullback (𝟙 X)).obj E.sheaf.obj)) (X.homOfLE_ι hle).symm) ≫
      (Scheme.Modules.pullbackComp j (Scheme.Opens.ι (I.comap (𝟙 X)).support.compl)).inv.app _ ≫
      (Scheme.Modules.pullback j).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq
            ⟨Scheme.Hom.resLE_comp_ι (𝟙 X) (I.compl_support_comap (𝟙 X)).le⟩).inv.app E.sheaf.obj ≫
          (Scheme.Modules.pullback idU).map φ ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq
            ⟨Scheme.Hom.resLE_comp_ι (𝟙 X) (I.compl_support_comap (𝟙 X)).le⟩).hom.app
            ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj) ≫
      (Scheme.Modules.pullbackComp j (Scheme.Opens.ι (I.comap (𝟙 X)).support.compl)).hom.app _ ≫
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj
          ((Scheme.Modules.pullback (𝟙 X)).obj
            ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj)) (X.homOfLE_ι hle)) =
    (Scheme.Modules.pullback (Scheme.Opens.ι I.support.compl)).map
        ((Scheme.Modules.pullbackId X).hom.app E.sheaf.obj) ≫ φ ≫
      (Scheme.Modules.pullback (Scheme.Opens.ι I.support.compl)).map
        ((Scheme.Modules.pullbackId X).inv.app
          ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj) := by
  intro hle j idU φ
  have hj : j ≫ idU = 𝟙 (I.support.compl : Scheme.{u}) := by
    dsimp only [j, idU]
    erw [Scheme.Hom.resLE_id, Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl]
  exact Scheme.Modules.pullbackCompIsoOfCommSq_conjugate_section (X.homOfLE_ι hle) hj
      ⟨Scheme.Hom.resLE_comp_ι (𝟙 X) (I.compl_support_comap (𝟙 X)).le⟩ φ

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
  apply ObjectProperty.hom_ext
  have hle : I.support.compl ≤ (I.comap (𝟙 X)).support.compl := by
    rw [Scheme.IdealSheafData.comap_id]
  have hcore := pullbackId_core σ I E
  dsimp only at hcore
  have hpid := (Scheme.Modules.pullbackId X).hom.naturality
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf))
  dsimp only [Functor.id_map] at hpid
  have hcancel : (Scheme.Modules.pullbackId X).inv.app
        ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf).obj ≫
      (Scheme.Modules.pullback (𝟙 X)).map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf)) ≫
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback σ).obj E.sheaf.obj) =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf) := by
    rw [hpid, Iso.inv_hom_id_app_assoc]
  rw [enlarge_pullbackIso_hom_hom (𝟙 X) hcomm hle E, reassoc_of% hcore,
    Scheme.Modules.pullbackCompIsoOfCommSq_id_inv_app σ hcomm E.sheaf.obj]
  simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, FiniteLocallyFreeSheaf.pullbackId_inv_app_hom,
    Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, reassoc_of% hcancel]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

/-- Pulling back along the identity endomorphism of `X` is naturally isomorphic to the identity
functor on relative difference connections. -/
def pullbackId {X : Scheme.{u}} (σ : X ⟶ X) (I : X.IdealSheafData)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 X := by simp) :
    pullback (𝟙 X) hcomm I ⋙
        enlarge σ (by rw [Scheme.IdealSheafData.comap_id]) ≅
      𝟭 (RelativeDifferenceConnection σ I) :=
  NatIso.ofComponents
    (fun E ↦ isoMk
      (eqToIso rfl ≪≫ (FiniteLocallyFreeSheaf.pullbackId X).app E.sheaf)
      (pullback_hom_comm_of_eq (by
        have h1 : ((pullback (𝟙 X) hcomm I ⋙
              enlarge σ (by rw [Scheme.IdealSheafData.comap_id])).obj E).iso.hom =
            (enlargeIso σ (by rw [Scheme.IdealSheafData.comap_id])
              ((pullback (𝟙 X) hcomm I).obj E)).hom := by
          dsimp only [Functor.comp_obj]; rw [enlarge_obj_iso]
        have h3 : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
              ((eqToIso rfl ≪≫ (FiniteLocallyFreeSheaf.pullbackId X).app E.sheaf).hom) ≫
            E.iso.hom ≫
            (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
              ((FiniteLocallyFreeSheaf.pullback σ).map
                ((eqToIso rfl ≪≫ (FiniteLocallyFreeSheaf.pullbackId X).app E.sheaf).inv)) =
            (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
              ((FiniteLocallyFreeSheaf.pullbackId X).hom.app E.sheaf) ≫
            E.iso.hom ≫
            (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
              ((FiniteLocallyFreeSheaf.pullback σ).map
                ((FiniteLocallyFreeSheaf.pullbackId X).inv.app E.sheaf)) := by
          simp only [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv, eqToIso.hom,
            eqToIso.inv, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact h1.trans ((pullbackId_hom_eq σ I hcomm E).trans h3.symm))))
    (fun f ↦ comp_isoMk_hom _ _ _ _ _ _ (by
      have h := (FiniteLocallyFreeSheaf.pullbackId X).hom.naturality f.hom.hom
      dsimp only [Functor.comp_obj, enlarge, pullback, Functor.comp_map, enlarge_map_hom,
        pullback_map_hom, Functor.id_obj, Functor.id_map] at h ⊢
      simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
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

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
