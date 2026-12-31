/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic

/-!
# Functoriality and coherence for relative difference connections

Divisor enlargement and equivariant pullback of relative difference connections are
compatible in the following ways.

* `enlargeId` and `enlargeComp` show that enlarging along the identity inclusion or composing
  two enlargements agrees with the identity and composite enlargement functors.
* `enlargeEquivOfComplEq` turns two ideal sheaves with the same open complement into an
  equivalence of categories. This applies in particular to thickening a pole divisor,
  since positive powers of an ideal sheaf have the same support.
* `changeCommonDivisor` compares regular horizontal maps computed with two different
  common effective Cartier pole divisors, even when their supports are incomparable.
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

/-- Enlargement across equal pole complements transports the original connection map. -/
lemma enlargeIso_hom_eq_of_eq {I J : X.IdealSheafData}
    (h : I.support.compl = J.support.compl) (E : RelativeDifferenceConnection σ J) :
    (enlargeIso σ h.le E).hom =
      (eqToHom (congrArg (fun U : X.Opens ↦
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).obj E.sheaf ⟶
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).obj
          ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)) h.symm)) E.iso.hom := by
  -- Unfold before generalizing because the type of `enlargeIso σ h.le E` still depends on `I`.
  rw [enlargeIso_hom_eq_restrictOpenHom]
  generalize I.support.compl = U at h ⊢
  subst U
  simp

/-- Enlarging along the identity inclusion of pole complements is naturally isomorphic to the
identity functor. -/
def enlargeId (I : X.IdealSheafData) :
    enlarge σ (le_refl I.support.compl) ≅ 𝟭 (RelativeDifferenceConnection σ I) :=
  isoOfSheafEq (fun E ↦ enlarge_obj_sheaf σ (le_refl I.support.compl) E)
    (fun E ↦ by
        rw [enlarge_obj_iso, enlargeIso_hom_eq_restrictOpenHom,
          FiniteLocallyFreeSheaf.restrictOpenHom_rfl]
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

/-- Composing two divisor enlargements is naturally isomorphic to enlarging directly along the
composite inclusion. -/
def enlargeComp {I'' I' I : X.IdealSheafData}
    (h₁ : I'.support.compl ≤ I.support.compl) (h₂ : I''.support.compl ≤ I'.support.compl) :
    enlarge σ h₁ ⋙ enlarge σ h₂ ≅ enlarge σ (h₂.trans h₁) :=
  isoOfSheafEq (fun E ↦ by simp only [Functor.comp_obj, enlarge_obj_sheaf])
    (fun E ↦ by
        have hc : (enlargeIso σ h₂ ((enlarge σ h₁).obj E)).hom =
            (enlargeIso σ (h₂.trans h₁) E).hom := by
          simp only [enlarge_obj_iso, enlargeIso_hom_eq_restrictOpenHom]
          exact FiniteLocallyFreeSheaf.restrictOpenHom_trans h₁ h₂ E.iso.hom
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

section CommonDivisor

open Scheme.IdealSheafData (compl_support_mul compl_support_mul_le_left compl_support_mul_le_right)

variable {σ} {I J K L : X.IdealSheafData}
    (i : K.support.compl ≤ I.support.compl) (j : K.support.compl ≤ J.support.compl)
    (k : L.support.compl ≤ K.support.compl)
    (E : RelativeDifferenceConnection σ I) (F : RelativeDifferenceConnection σ J)

/-- Enlarge a horizontal map between two presentations at a common pole divisor. The two
composition comparisons identify the source and target with their direct enlargements. -/
def enlargeHom (f : (enlarge σ i).obj E ⟶ (enlarge σ j).obj F) :
    (enlarge σ (k.trans i)).obj E ⟶ (enlarge σ (k.trans j)).obj F :=
  Iso.homCongr ((enlargeComp σ i k).app E) ((enlargeComp σ j k).app F) ((enlarge σ k).map f)

@[simp] lemma enlargeHom_hom_hom (f : (enlarge σ i).obj E ⟶ (enlarge σ j).obj F) :
    (enlargeHom i j k E F f).hom.hom = f.hom.hom := by
  simp only [enlargeHom, Iso.homCongr_apply, Iso.app_inv, Iso.app_hom,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    enlargeComp_inv_app_hom_hom, enlargeComp_hom_app_hom_hom, enlarge_map_hom]
  -- Enlargement retains the same sheaves, so both transports are identities.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A further enlargement gives the same maps whenever it is full. For an effective
Cartier divisor this follows from `enlarge_full`. -/
def enlargeHomEquiv [(enlarge σ k).Full] :
    ((enlarge σ i).obj E ⟶ (enlarge σ j).obj F) ≃
      ((enlarge σ (k.trans i)).obj E ⟶ (enlarge σ (k.trans j)).obj F) :=
  (Functor.FullyFaithful.ofFullyFaithful (enlarge σ k)).homEquiv.trans
    (Iso.homCongr ((enlargeComp σ i k).app E) ((enlargeComp σ j k).app F))

@[simp] lemma enlargeHomEquiv_apply [(enlarge σ k).Full]
    (f : (enlarge σ i).obj E ⟶ (enlarge σ j).obj F) :
    enlargeHomEquiv i j k E F f = enlargeHom i j k E F f := (rfl)

@[simp] lemma enlargeHomEquiv_symm_hom_hom [(enlarge σ k).Full]
    (f : (enlarge σ (k.trans i)).obj E ⟶ (enlarge σ (k.trans j)).obj F) :
    ((enlargeHomEquiv i j k E F).symm f).hom.hom = f.hom.hom := by
  obtain ⟨g, rfl⟩ := (enlargeHomEquiv i j k E F).surjective f
  rw [Equiv.symm_apply_apply, enlargeHomEquiv_apply, enlargeHom_hom_hom]

variable (i' : L.support.compl ≤ I.support.compl) (j' : L.support.compl ≤ J.support.compl)
    (hK : K.IsEffectiveCartier) (hL : L.IsEffectiveCartier)

/-- The comparison of regular horizontal maps is independent of the common effective
Cartier divisor. The two pole complements need not be comparable. Both comparisons
factor through the intersection of the original complements. -/
def changeCommonDivisor (hK : K.IsEffectiveCartier) (hL : L.IsEffectiveCartier) :
    ((enlarge σ i).obj E ⟶ (enlarge σ j).obj F) ≃
      ((enlarge σ i').obj E ⟶ (enlarge σ j').obj F) :=
  let a := compl_support_mul_le_left I J
  let b := compl_support_mul_le_right I J
  let u := (le_inf i j).trans (compl_support_mul I J).ge
  let v := (le_inf i' j').trans (compl_support_mul I J).ge
  have := enlarge_full σ u hK
  have := enlarge_full σ v hL
  (enlargeHomEquiv a b u E F).symm.trans (enlargeHomEquiv a b v E F)

@[simp] lemma changeCommonDivisor_hom_hom
    (f : (enlarge σ i).obj E ⟶ (enlarge σ j).obj F) :
    (changeCommonDivisor i j E F i' j' hK hL f).hom.hom = f.hom.hom := by
  simp only [changeCommonDivisor, Equiv.trans_apply, enlargeHomEquiv_apply, enlargeHom_hom_hom,
    enlargeHomEquiv_symm_hom_hom]
  -- Both enlargements retain the same source and target sheaves.
  rfl

@[simp] lemma changeCommonDivisor_symm :
    (changeCommonDivisor i j E F i' j' hK hL).symm =
      changeCommonDivisor i' j' E F i j hL hK := (rfl)

@[simp] lemma changeCommonDivisor_self :
    changeCommonDivisor i j E F i j hK hK = Equiv.refl _ := by
  exact Equiv.ext fun f ↦ hom_ext (changeCommonDivisor_hom_hom i j E F i j hK hK f)

@[simp] lemma changeCommonDivisor_trans {M : X.IdealSheafData}
    (i'' : M.support.compl ≤ I.support.compl) (j'' : M.support.compl ≤ J.support.compl)
    (hM : M.IsEffectiveCartier) :
    (changeCommonDivisor i j E F i' j' hK hL).trans
      (changeCommonDivisor i' j' E F i'' j'' hL hM) =
        changeCommonDivisor i j E F i'' j'' hK hM := by
  apply Equiv.ext
  intro f
  apply hom_ext
  simp only [Equiv.trans_apply, changeCommonDivisor_hom_hom]
  -- The underlying maps are unchanged by each enlargement.
  rfl

@[simp] lemma changeCommonDivisor_id :
    changeCommonDivisor i i E E i' i' hK hL (𝟙 _) = 𝟙 _ := by
  apply hom_ext
  rw [changeCommonDivisor_hom_hom]
  -- Both inserter identities project to the identity on the unchanged sheaf E.sheaf.
  rfl

lemma changeCommonDivisor_comp {N : X.IdealSheafData}
    (n : K.support.compl ≤ N.support.compl) (n' : L.support.compl ≤ N.support.compl)
    (G : RelativeDifferenceConnection σ N)
    (f : (enlarge σ i).obj E ⟶ (enlarge σ j).obj F)
    (g : (enlarge σ j).obj F ⟶ (enlarge σ n).obj G) :
    changeCommonDivisor i n E G i' n' hK hL (f ≫ g) =
      changeCommonDivisor i j E F i' j' hK hL f ≫
        changeCommonDivisor j n F G j' n' hK hL g := by
  apply hom_ext
  simp only [changeCommonDivisor_hom_hom, ObjectProperty.FullSubcategory.comp_hom,
    Inserter.comp_hom]
  -- Composition is that of the original sheaf morphisms.
  rfl

/-- Transport a regular horizontal isomorphism to a different common pole divisor. -/
def changeCommonDivisorIso (e : (enlarge σ i).obj E ≅ (enlarge σ j).obj F)
    (hK : K.IsEffectiveCartier) (hL : L.IsEffectiveCartier) :
    (enlarge σ i').obj E ≅ (enlarge σ j').obj F where
  hom := changeCommonDivisor i j E F i' j' hK hL e.hom
  inv := changeCommonDivisor j i F E j' i' hK hL e.inv
  hom_inv_id := by
    rw [← changeCommonDivisor_comp, e.hom_inv_id, changeCommonDivisor_id]
  inv_hom_id := by
    rw [← changeCommonDivisor_comp, e.inv_hom_id, changeCommonDivisor_id]

@[simp] lemma changeCommonDivisorIso_hom (e : (enlarge σ i).obj E ≅ (enlarge σ j).obj F) :
    (changeCommonDivisorIso i j E F i' j' e hK hL).hom =
      changeCommonDivisor i j E F i' j' hK hL e.hom := (rfl)

@[simp] lemma changeCommonDivisorIso_inv (e : (enlarge σ i).obj E ≅ (enlarge σ j).obj F) :
    (changeCommonDivisorIso i j E F i' j' e hK hL).inv =
      changeCommonDivisor j i F E j' i' hK hL e.inv := (rfl)

end CommonDivisor

end Enlargement

section PullbackCoherence

private lemma enlargePullbackIso_hom_eq {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {I' I : X.IdealSheafData}
    (hle : I'.support.compl ≤ I.support.compl)
    (hle' : (I'.comap h).support.compl ≤ (I.comap h).support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (pullbackIso h hcomm I' ((enlarge σ hle).obj E)).hom =
      (enlargeIso σ' hle' ((pullback h hcomm I).obj E)).hom := by
  simp only [enlarge_obj_iso, enlargeIso_hom_eq_restrictOpenHom, pullback_obj_iso,
    pullbackIso_hom_eq_pullbackOpenHom]
  dsimp only [enlarge, pullback, mk_sheaf]
  simp only [
    FiniteLocallyFreeSheaf.restrictOpenHom_comp, FiniteLocallyFreeSheaf.restrictOpenHom_map,
    Scheme.Hom.restrictOpenHom_pullbackOpenHom,
    Scheme.Hom.pullbackOpenHom_restrictOpenHom]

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
  simp only [enlargeIso_hom_eq_restrictOpenHom, pullback_obj_iso,
    pullbackIso_hom_eq_pullbackOpenHom]
  dsimp only [pullback, mk_sheaf]
  simp only [
    FiniteLocallyFreeSheaf.restrictOpenHom_comp,
    Scheme.Hom.restrictOpenHom_pullbackOpenHom,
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
open Scheme.Hom
open Scheme.Opens (ι)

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
  simp only [enlarge_obj_iso, enlargeIso_hom_eq_restrictOpenHom, pullback_obj_iso,
    pullbackIso_hom_eq_pullbackOpenHom]
  dsimp only [RelativeDifferenceConnection.enlarge, RelativeDifferenceConnection.pullback, mk_sheaf]
  exact p.restrictOpenHom_pullbackOpenHom_equivariant_comp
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
