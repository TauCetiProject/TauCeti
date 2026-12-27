/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Transport

/-!
# Transport of relative difference connections

Present a connection over the complement of the allowed poles by a single composite
pullback. This presentation is compatible with enlargement and gives a natural
isomorphism when the functors agree after forgetting the connections and the flat maps coincide.
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.IdealSheafData

universe u

noncomputable section

section FlatIso

variable {X : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}

/-- The flat presentation `U.ι^* E ≅ (U.ι ≫ σ)^* E` of a connection isomorphism. -/
def isoCompPullbackComp (E : RelativeDifferenceConnection σ I) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj E.sheaf ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj E.sheaf :=
  E.iso ≪≫ (pullbackComp (Scheme.Opens.ι I.support.compl) σ).app E.sheaf

@[simp] lemma isoCompPullbackComp_hom (E : RelativeDifferenceConnection σ I) :
    (isoCompPullbackComp E).hom =
      E.iso.hom ≫ (pullbackComp (Scheme.Opens.ι I.support.compl) σ).hom.app E.sheaf := (rfl)

@[simp] lemma isoCompPullbackComp_inv (E : RelativeDifferenceConnection σ I) :
    (isoCompPullbackComp E).inv =
      (pullbackComp (Scheme.Opens.ι I.support.compl) σ).inv.app E.sheaf ≫ E.iso.inv := (rfl)

/-- Flat presentation of an enlarged connection is the transport of the original along the open
inclusion. -/
lemma isoCompPullbackComp_enlarge_hom {I' : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (isoCompPullbackComp ((enlarge σ h).obj E)).hom =
      pullbackTransport (X.homOfLE h) (X.homOfLE_ι h)
        (by rw [← Category.assoc, X.homOfLE_ι]) (isoCompPullbackComp E).hom := by
  apply ObjectProperty.hom_ext
  rw [isoCompPullbackComp_hom, enlarge_obj_iso]
  -- Rewriting the sheaf alone would change the endpoints of the dependent isomorphism.
  change ((enlargeIso σ h E).hom ≫
      (pullbackComp (Scheme.Opens.ι I'.support.compl) σ).hom.app E.sheaf).hom = _
  simp only [isoCompPullbackComp_hom, enlargeIso_hom_eq_restrictOpenHom,
    FiniteLocallyFreeSheaf.restrictOpenHom_def, pullbackTransport_hom,
    ObjectProperty.FullSubcategory.comp_hom, Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_hom_app, eqToHom_app,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_inv_app, ObjectProperty.eqToHom_hom,
    pullbackComp_app_hom_hom, pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    Functor.map_comp, Functor.comp_obj, Scheme.Modules.pullbackCongr,
    eqToHom_map, CategoryTheory.Functor.map_id, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, eqToHom_trans]
  rw [NatTrans.congr
    (Scheme.Modules.pullbackComp (X.homOfLE h) (Scheme.Opens.ι I.support.compl)).hom
    (pullback_obj_obj σ E.sheaf)]
  simp only [eqToHom_map, Functor.comp_obj, Category.assoc, eqToHom_trans_assoc]
  have hcomp := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
    (X.homOfLE h) (Scheme.Opens.ι I.support.compl) σ E.sheaf.obj
  have hcg := Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app
    (X.homOfLE_ι h) σ E.sheaf.obj
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app] at hcg
  rw [reassoc_of% hcomp, reassoc_of% hcg]
  simp only [eqToHom_trans]

/-- Inverse flat presentation of an enlarged connection is the transport of the original inverse. -/
lemma isoCompPullbackComp_enlarge_inv {I' : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (isoCompPullbackComp ((enlarge σ h).obj E)).inv =
      pullbackTransport (X.homOfLE h)
        (by rw [← Category.assoc, X.homOfLE_ι]) (X.homOfLE_ι h) (isoCompPullbackComp E).inv := by
  have heq : isoCompPullbackComp ((enlarge σ h).obj E) =
      pullbackTransportIso (X.homOfLE h) (X.homOfLE_ι h)
        (by rw [← Category.assoc, X.homOfLE_ι]) (isoCompPullbackComp E) :=
    Iso.ext ((isoCompPullbackComp_enlarge_hom h E).trans (pullbackTransportIso_hom ..).symm)
  exact (congrArg Iso.inv heq).trans (pullbackTransportIso_inv ..)

/-- The flat connection morphism on an identified underlying sheaf. -/
abbrev flatHomOn {E : RelativeDifferenceConnection σ I} {S : FiniteLocallyFreeSheaf X}
    (hS : E.sheaf = S) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj S ⟶
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj S :=
  eqToHom (congrArg
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj hS.symm) ≫
    (isoCompPullbackComp E).hom ≫
    eqToHom (congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj hS)

/-- The inverse flat morphism on an identified underlying sheaf. -/
abbrev flatInvOn {E : RelativeDifferenceConnection σ I} {S : FiniteLocallyFreeSheaf X}
    (hS : E.sheaf = S) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj S ⟶
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj S :=
  eqToHom (congrArg
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj hS.symm) ≫
    (isoCompPullbackComp E).inv ≫
    eqToHom (congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj hS)

lemma flatHomOn_enlarge {I' : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) {S : FiniteLocallyFreeSheaf X} (hS : E.sheaf = S) :
    flatHomOn (E := (enlarge σ h).obj E) ((enlarge_obj_sheaf σ h E).trans hS) =
      pullbackTransport (X.homOfLE h) (X.homOfLE_ι h)
        (by rw [← Category.assoc, X.homOfLE_ι]) (flatHomOn hS) := by
  subst hS
  simp only [flatHomOn, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact isoCompPullbackComp_enlarge_hom h E

lemma flatInvOn_enlarge {I' : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) {S : FiniteLocallyFreeSheaf X} (hS : E.sheaf = S) :
    flatInvOn (E := (enlarge σ h).obj E) ((enlarge_obj_sheaf σ h E).trans hS) =
      pullbackTransport (X.homOfLE h) (by rw [← Category.assoc, X.homOfLE_ι])
        (X.homOfLE_ι h) (flatInvOn hS) := by
  subst hS
  simp only [flatInvOn, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact isoCompPullbackComp_enlarge_inv h E

private lemma comm_eqToHom_of_flatHomOn {E F : RelativeDifferenceConnection σ I}
    {S : FiniteLocallyFreeSheaf X} (hE : E.sheaf = S) (hF : F.sheaf = S)
    (h : flatHomOn hE = flatHomOn hF) :
    E.iso.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ).map (eqToHom (hE.trans hF.symm))) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        (eqToHom (hE.trans hF.symm)) ≫ F.iso.hom := by
  apply (cancel_mono ((pullbackComp (Scheme.Opens.ι I.support.compl) σ).hom.app F.sheaf)).mp
  have hnat := (pullbackComp (Scheme.Opens.ι I.support.compl) σ).hom.naturality
    (eqToHom (hE.trans hF.symm))
  dsimp only [Functor.comp_map] at hnat
  have h' := congrArg (fun φ ↦
    eqToHom (congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj hE) ≫
      φ ≫ eqToHom (congrArg
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj hF.symm)) h
  rw [Category.assoc, hnat, ← Category.assoc, ← isoCompPullbackComp_hom]
  simpa [flatHomOn, isoCompPullbackComp_hom, eqToHom_map, Category.assoc] using h'

/-- Equal flat morphisms on identified sheaves give a natural isomorphism of functors
whose composites with the forgetful functor agree on objects and morphisms. -/
def natIsoOfFlatHomOn {C : Type*} [Category* C]
    {F G : C ⥤ RelativeDifferenceConnection σ I}
    (hFG : F ⋙ forget σ I = G ⋙ forget σ I) {S : C → FiniteLocallyFreeSheaf X}
    (hF : ∀ E, (F.obj E).sheaf = S E) (hG : ∀ E, (G.obj E).sheaf = S E)
    (hflat : ∀ E, flatHomOn (hF E) = flatHomOn (hG E)) : F ≅ G :=
  NatIso.ofComponents (fun E ↦
    isoMk (eqToIso ((hF E).trans (hG E).symm))
      (comm_eqToHom_of_flatHomOn (hF E) (hG E) (hflat E)))
    (fun {E₁ E₂} f ↦ comp_isoMk_hom _ _ _ _ _ _ (by
      have hnat := (eqToIso hFG).hom.naturality f
      simp only [Functor.comp_obj, Functor.comp_map, forget_map, eqToIso.hom,
        eqToHom_app] at hnat
      exact hnat))

@[simp] lemma natIsoOfFlatHomOn_hom_app_hom {C : Type*} [Category* C]
    {F G : C ⥤ RelativeDifferenceConnection σ I}
    (hFG : F ⋙ forget σ I = G ⋙ forget σ I) {S : C → FiniteLocallyFreeSheaf X}
    (hF : ∀ E, (F.obj E).sheaf = S E) (hG : ∀ E, (G.obj E).sheaf = S E) (hflat) (E : C) :
    ((natIsoOfFlatHomOn hFG hF hG hflat).hom.app E).hom.hom =
      eqToHom ((hF E).trans (hG E).symm) := by
  exact isoMk_hom_hom_hom _ _

@[simp] lemma natIsoOfFlatHomOn_inv_app_hom {C : Type*} [Category* C]
    {F G : C ⥤ RelativeDifferenceConnection σ I}
    (hFG : F ⋙ forget σ I = G ⋙ forget σ I) {S : C → FiniteLocallyFreeSheaf X}
    (hF : ∀ E, (F.obj E).sheaf = S E) (hG : ∀ E, (G.obj E).sheaf = S E) (hflat) (E : C) :
    ((natIsoOfFlatHomOn hFG hF hG hflat).inv.app E).hom.hom =
      eqToHom ((hG E).trans (hF E).symm) := by
  exact isoMk_inv_hom_hom _ _

end FlatIso

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
