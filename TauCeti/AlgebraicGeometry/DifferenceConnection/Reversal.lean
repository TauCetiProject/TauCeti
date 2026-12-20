/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Transport
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Reversal of relative difference connections

Let `X` be a scheme with an automorphism `σ : X ≅ X` and an ideal sheaf `I : X.IdealSheafData`
defining the allowed pole locus `D = V(I)`. Writing `τ = σ.inv`, the *reversal* of a relative
difference connection `(E, A)` on `(X, σ, I)` is the relative difference connection `(E, τ^*(A⁻¹))`
on `(X, τ, I.comap τ)`, where the reversed allowed pole locus has support `σ(Supp D)`
(`AlgebraicGeometry.Scheme.IdealSheafData.coe_support_comap_inv`).

This file constructs:
* the reversal functor `reverse σ I` (acting identically on underlying sheaf morphisms), showing
  that it is faithful, full, additive, and an equivalence of categories;
* the involutive isomorphism `reverseReverseIso` and equivalence `reverseEquivalence`;
* natural compatibility with divisor enlargement (`reverseEnlargeIso`).

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.IdealSheafData

universe u

noncomputable section

section Reversal

variable {X : Scheme.{u}} (σ : X ≅ X) (I : X.IdealSheafData)

/-- The connection isomorphism `τ^*(A⁻¹)` of the reversed connection on
`(X, σ.inv, I.comap σ.inv)`. -/
def reverseIso (E : RelativeDifferenceConnection σ.hom I) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)).obj E.sheaf ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ.inv).obj E.sheaf) :=
  let sqτ : CommSq (complSupportComapIso σ I).hom (Scheme.Opens.ι (I.comap σ.inv).support.compl)
      (Scheme.Opens.ι I.support.compl) σ.inv := ⟨complSupportComapIso_hom_comp_ι σ I⟩
  (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)).mapIso
      ((pullbackCompIsoId σ.inv_hom_id).symm.app E.sheaf) ≪≫
    (pullbackCompIsoOfCommSq sqτ).symm.app ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.sheaf) ≪≫
    (FiniteLocallyFreeSheaf.pullback (complSupportComapIso σ I).hom).mapIso E.iso.symm ≪≫
    (pullbackCompIsoOfCommSq sqτ).app E.sheaf

/-- Explicit formula for the forward arrow of `reverseIso`. -/
lemma reverseIso_hom (E : RelativeDifferenceConnection σ.hom I) :
    let sqτ : CommSq (complSupportComapIso σ I).hom (Scheme.Opens.ι (I.comap σ.inv).support.compl)
        (Scheme.Opens.ι I.support.compl) σ.inv := ⟨complSupportComapIso_hom_comp_ι σ I⟩
    (reverseIso σ I E).hom =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)).map
        ((pullbackCompIsoId σ.inv_hom_id).inv.app E.sheaf) ≫
      (pullbackCompIsoOfCommSq sqτ).inv.app ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (complSupportComapIso σ I).hom).map E.iso.inv ≫
      (pullbackCompIsoOfCommSq sqτ).hom.app E.sheaf := (rfl)

/-- A sheaf morphism intertwines the reversed connections exactly when it intertwines the original
connections. -/
lemma reverse_comm_iff {E F : RelativeDifferenceConnection σ.hom I} (f : E.sheaf ⟶ F.sheaf) :
    let V := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)
    let T := FiniteLocallyFreeSheaf.pullback σ.inv
    (reverseIso σ I E).hom ≫ V.map (T.map f) = V.map f ≫ (reverseIso σ I F).hom ↔
      E.iso.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ.hom).map f) =
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map f ≫ F.iso.hom := by
  let U := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
  let V := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)
  let S := FiniteLocallyFreeSheaf.pullback σ.hom
  let T := FiniteLocallyFreeSheaf.pullback σ.inv
  let τ := FiniteLocallyFreeSheaf.pullback (complSupportComapIso σ I).hom
  let sqτ : CommSq (complSupportComapIso σ I).hom (Scheme.Opens.ι (I.comap σ.inv).support.compl)
      (Scheme.Opens.ι I.support.compl) σ.inv := ⟨complSupportComapIso_hom_comp_ι σ I⟩
  let α : V ≅ (S ⋙ U) ⋙ τ :=
    (Functor.leftUnitor V).symm ≪≫
      Functor.isoWhiskerRight (pullbackCompIsoId σ.inv_hom_id).symm V ≪≫
      Functor.associator S T V ≪≫
      Functor.isoWhiskerLeft S (pullbackCompIsoOfCommSq sqτ).symm ≪≫
      (Functor.associator S U τ).symm
  let β : U ⋙ τ ≅ T ⋙ V := pullbackCompIsoOfCommSq sqτ
  have hα : ∀ M, α.hom.app M =
      V.map ((pullbackCompIsoId σ.inv_hom_id).inv.app M) ≫
        (pullbackCompIsoOfCommSq sqτ).inv.app (S.obj M) := fun M ↦ by
    dsimp only [α, Iso.trans_hom, Iso.symm_hom, Functor.leftUnitor_inv_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.associator_hom_app,
      Functor.associator_inv_app, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
  have h1 := NatIso.naturality_conj_iff α β (τ.map E.iso.inv) (τ.map F.iso.inv) f
  have h2 := τ.map_injective.eq_iff
    (a := E.iso.inv ≫ U.map f) (b := U.map (S.map f) ≫ F.iso.inv)
  have h3 : E.iso.inv ≫ U.map f = U.map (S.map f) ≫ F.iso.inv ↔
      E.iso.hom ≫ U.map (S.map f) = U.map f ≫ F.iso.hom := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, eq_comm]
  refine Iff.trans ?_ (h1.trans ?_)
  · simp only [reverseIso_hom, hα, β, Functor.comp_map, Category.assoc]; rfl
  · simp only [Functor.comp_map, ← Functor.map_comp]; exact h2.trans h3

-- reverse_obj_iso and reverse_map_hom require the object projection to reduce in their types.
/-- Reversal of relative difference connections: sends `(E, A)` on `(X, σ, I)` to `(E, τ^*(A⁻¹))`
on `(X, τ, I.comap τ)` with `τ = σ.inv`, and acts identically on horizontal maps. -/
@[expose]
def reverse :
    RelativeDifferenceConnection σ.hom I ⥤ RelativeDifferenceConnection σ.inv (I.comap σ.inv) where
  obj E := mk E.sheaf (reverseIso σ I E)
  map f := homMk f.hom.hom (by
    rw [mk_iso, mk_iso]; exact (reverse_comm_iff σ I f.hom.hom).mpr (comm f))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp] lemma reverse_obj_sheaf (E : RelativeDifferenceConnection σ.hom I) :
    ((reverse σ I).obj E).sheaf = E.sheaf := (rfl)

@[simp] lemma reverse_obj_iso (E : RelativeDifferenceConnection σ.hom I) :
    ((reverse σ I).obj E).iso = reverseIso σ I E := mk_iso E.sheaf (reverseIso σ I E)

@[simp] lemma reverse_map_hom {E F : RelativeDifferenceConnection σ.hom I} (f : E ⟶ F) :
    ((reverse σ I).map f).hom.hom = f.hom.hom := (rfl)

/-- Reversal commutes with the forgetful functor to finite locally free sheaves. -/
@[simp]
lemma reverse_comp_forget : reverse σ I ⋙ forget σ.inv (I.comap σ.inv) = forget σ.hom I := (rfl)

instance reverse_additive : (reverse σ I).Additive where
  map_add := hom_ext rfl

/-- The flat presentation of the reversed connection is the transport of the inverse flat
presentation along `complSupportComapIso σ I`. -/
lemma isoCompPullbackComp_reverse_hom (E : RelativeDifferenceConnection σ.hom I) :
    (isoCompPullbackComp ((reverse σ I).obj E)).hom =
      pullbackTransport (complSupportComapIso σ I).hom
        (by rw [← Category.assoc, complSupportComapIso_hom_comp_ι, Category.assoc, σ.inv_hom_id,
          Category.comp_id])
        (complSupportComapIso_hom_comp_ι σ I) (isoCompPullbackComp E).inv := by
  let τ := (complSupportComapIso σ I).hom
  let U := Scheme.Opens.ι I.support.compl
  let V := Scheme.Opens.ι (I.comap σ.inv).support.compl
  have hτ : τ ≫ U = V ≫ σ.inv := complSupportComapIso_hom_comp_ι σ I
  apply ObjectProperty.hom_ext
  rw [isoCompPullbackComp_hom, reverse_obj_iso]
  -- The sheaf occurs in both endpoints of the isomorphism, so use definitional equality.
  change ((reverseIso σ I E).hom ≫ (pullbackComp V σ.inv).hom.app E.sheaf).hom = _
  simp only [isoCompPullbackComp_inv, reverseIso_hom, pullbackTransport_hom,
    ObjectProperty.FullSubcategory.comp_hom, pullbackComp_app_hom_hom, pullbackComp_inv_app_hom,
    pullbackCompIsoId_inv_app_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    pullbackCompIsoOfCommSq_hom_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    Functor.map_comp, Scheme.Modules.pullbackCongr, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
  rw [NatTrans.congr (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hτ⟩).inv
    (pullback_obj_obj σ.hom E.sheaf)]
  simp only [eqToHom_map, Functor.comp_obj, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  have hL : (Scheme.Modules.pullback V).map
        ((Scheme.Modules.pullbackCompIsoId σ.inv_hom_id).inv.app E.sheaf.obj) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hτ⟩).inv.app
        ((Scheme.Modules.pullback σ.hom).obj E.sheaf.obj) =
      (Scheme.Modules.pullbackCongr
        (by rw [← Category.assoc, hτ, Category.assoc, σ.inv_hom_id, Category.comp_id])).inv.app
        E.sheaf.obj ≫
      (Scheme.Modules.pullbackComp τ (U ≫ σ.hom)).inv.app E.sheaf.obj ≫
      (Scheme.Modules.pullback τ).map ((Scheme.Modules.pullbackComp U σ.hom).inv.app E.sheaf.obj) :=
    by
      rw [← Category.assoc, ← Scheme.Modules.pullbackCompIsoOfCommSq_retraction_inv_app
        hτ σ.inv_hom_id E.sheaf.obj]
      simp only [Category.assoc]
      rw [← Functor.map_comp, Iso.hom_inv_id_app]
      dsimp only [Functor.comp_obj]
      simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  have hR : (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hτ⟩).hom.app E.sheaf.obj ≫
      (Scheme.Modules.pullbackComp V σ.inv).hom.app E.sheaf.obj =
      (Scheme.Modules.pullbackComp τ U).hom.app E.sheaf.obj ≫
      (Scheme.Modules.pullbackCongr hτ).hom.app E.sheaf.obj := by
    simp [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
  rw [reassoc_of% hL, reassoc_of% hR]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app,
    eqToHom_trans_assoc, eqToHom_trans]
  rfl

/-- The inverse flat presentation of the reversed connection is the transport of the original. -/
lemma isoCompPullbackComp_reverse_inv (E : RelativeDifferenceConnection σ.hom I) :
    (isoCompPullbackComp ((reverse σ I).obj E)).inv =
      pullbackTransport (complSupportComapIso σ I).hom
        (complSupportComapIso_hom_comp_ι σ I)
        (by rw [← Category.assoc, complSupportComapIso_hom_comp_ι, Category.assoc, σ.inv_hom_id,
          Category.comp_id])
        (isoCompPullbackComp E).hom := by
  have heq : isoCompPullbackComp ((reverse σ I).obj E) =
      pullbackTransportIso (complSupportComapIso σ I).hom
        (by rw [← Category.assoc, complSupportComapIso_hom_comp_ι, Category.assoc, σ.inv_hom_id,
          Category.comp_id])
        (complSupportComapIso_hom_comp_ι σ I) (isoCompPullbackComp E).symm :=
    Iso.ext ((isoCompPullbackComp_reverse_hom σ I E).trans
      (pullbackTransportIso_hom (complSupportComapIso σ I).hom _ _
        (isoCompPullbackComp E).symm).symm)
  exact (congrArg Iso.inv heq).trans (pullbackTransportIso_inv ..)

private lemma flatHomOn_reverse (E : RelativeDifferenceConnection σ.hom I)
    {S : FiniteLocallyFreeSheaf X} (hS : E.sheaf = S) :
    flatHomOn (E := (reverse σ I).obj E) ((reverse_obj_sheaf σ I E).trans hS) =
      pullbackTransport (complSupportComapIso σ I).hom
        (by rw [complSupportComapIso_hom_comp_ι_assoc, σ.inv_hom_id, Category.comp_id])
        (complSupportComapIso_hom_comp_ι σ I) (flatInvOn hS) := by
  subst hS
  simp only [flatHomOn, flatInvOn, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact isoCompPullbackComp_reverse_hom σ I E

private lemma flatInvOn_reverse (E : RelativeDifferenceConnection σ.hom I)
    {S : FiniteLocallyFreeSheaf X} (hS : E.sheaf = S) :
    flatInvOn (E := (reverse σ I).obj E) ((reverse_obj_sheaf σ I E).trans hS) =
      pullbackTransport (complSupportComapIso σ I).hom (complSupportComapIso_hom_comp_ι σ I)
        (by rw [complSupportComapIso_hom_comp_ι_assoc, σ.inv_hom_id, Category.comp_id])
        (flatHomOn hS) := by
  subst hS
  simp only [flatHomOn, flatInvOn, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact isoCompPullbackComp_reverse_inv σ I E

end Reversal

section Compatibility

variable {X : Scheme.{u}}

private lemma reverseEnlarge_comp_forget (σ : X ≅ X) {I' I : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl) :
    (enlarge σ.hom h ⋙ reverse σ I') ⋙ forget σ.inv (I'.comap σ.inv) =
    (reverse σ I ⋙ enlarge σ.inv (by
      rw [I'.compl_support_comap σ.inv, I.compl_support_comap σ.inv]; exact fun _ hx ↦ h hx)) ⋙
      forget σ.inv (I'.comap σ.inv) := by
  rw [Functor.assoc, reverse_comp_forget, enlarge_comp_forget,
    Functor.assoc, enlarge_comp_forget, reverse_comp_forget]

/-- Reversal commutes with divisor enlargement. -/
def reverseEnlargeIso (σ : X ≅ X) {I' I : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl) :
    enlarge σ.hom h ⋙ reverse σ I' ≅
      reverse σ I ⋙ enlarge σ.inv (by
        rw [I'.compl_support_comap σ.inv, I.compl_support_comap σ.inv]; exact fun _ hx ↦ h hx) :=
  natIsoOfFlatHomOn (reverseEnlarge_comp_forget σ h)
    (fun E ↦ (reverse_obj_sheaf ..).trans (enlarge_obj_sheaf σ.hom h E))
    (fun E ↦ (enlarge_obj_sheaf σ.inv _ _).trans (reverse_obj_sheaf σ I E))
    (fun E ↦ by
      dsimp only [Functor.comp_obj]
      rw [flatHomOn_reverse σ I' _ (enlarge_obj_sheaf σ.hom h E), flatInvOn_enlarge h E rfl,
        flatHomOn_enlarge (σ := σ.inv) _ _ (reverse_obj_sheaf σ I E), flatHomOn_reverse σ I E rfl,
        pullbackTransport_comp_map, pullbackTransport_comp_map]
      have hmor : (complSupportComapIso σ I').hom ≫ X.homOfLE h =
          X.homOfLE (by rw [I'.compl_support_comap σ.inv, I.compl_support_comap σ.inv]
                        exact fun _ hx ↦ h hx) ≫ (complSupportComapIso σ I).hom :=
        (cancel_mono (Scheme.Opens.ι I.support.compl)).mp <| by
          simp only [Category.assoc, Scheme.homOfLE_ι, complSupportComapIso_hom_comp_ι,
            Scheme.homOfLE_ι_assoc]
      exact pullbackTransport_congr hmor _ _ _ _ _)

@[simp] lemma reverseEnlargeIso_hom_app_hom (σ : X ≅ X) {I' I : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ.hom I) :
    ((reverseEnlargeIso σ h).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) :=
  natIsoOfFlatHomOn_hom_app_hom ..

@[simp] lemma reverseEnlargeIso_inv_app_hom (σ : X ≅ X) {I' I : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ.hom I) :
    ((reverseEnlargeIso σ h).inv.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) :=
  natIsoOfFlatHomOn_inv_app_hom ..

end Compatibility

section Equivalence

variable {X : Scheme.{u}} (σ : X ≅ X) (I : X.IdealSheafData)

private lemma reverseReverse_comp_forget :
    (reverse σ I ⋙ reverse σ.symm (I.comap σ.inv) ⋙
      enlarge σ.hom (by simp)) ⋙ forget σ.hom I =
    forget σ.hom I := by
  -- Keep the dependent comap index in the form produced by enlarge_comp_forget.
  rw [Functor.assoc, Functor.assoc, enlarge_comp_forget,
    show reverse σ.symm (I.comap σ.inv) ⋙ forget σ.hom ((I.comap σ.inv).comap σ.symm.inv) =
      forget σ.inv (I.comap σ.inv) from reverse_comp_forget σ.symm (I.comap σ.inv),
    reverse_comp_forget]

/-- Reversing twice and enlarging back to `I` is naturally isomorphic to the identity functor. -/
def reverseReverseIso :
    reverse σ I ⋙ reverse σ.symm (I.comap σ.inv) ⋙
        enlarge σ.hom (by simp) ≅
      𝟭 (RelativeDifferenceConnection σ.hom I) :=
  natIsoOfFlatHomOn (reverseReverse_comp_forget σ I)
    (fun E ↦ (enlarge_obj_sheaf σ.hom _ _).trans
      ((reverse_obj_sheaf ..).trans (reverse_obj_sheaf ..)))
    (fun _ ↦ rfl) (fun E ↦ by
      have hE₁ : ((reverse σ I).obj E).sheaf = E.sheaf := reverse_obj_sheaf σ I E
      have hE₂ : ((reverse σ.symm (I.comap σ.inv)).obj ((reverse σ I).obj E)).sheaf = E.sheaf :=
        (reverse_obj_sheaf ..).trans hE₁
      dsimp only [Functor.comp_obj]
      rw [flatHomOn_enlarge (σ := σ.hom) _ _ hE₂,
        flatHomOn_reverse σ.symm (I.comap σ.inv) _ hE₁,
        flatInvOn_reverse σ I E rfl,
        pullbackTransport_comp_map, pullbackTransport_comp_map]
      have h : X.homOfLE (by simp) ≫ (complSupportComapIso σ.symm (I.comap σ.inv)).hom =
          (complSupportComapIso σ I).inv :=
        (cancel_mono (Scheme.Opens.ι (I.comap σ.inv).support.compl)).mp <| by
          simp only [Category.assoc, complSupportComapIso_hom_comp_ι, Iso.symm_inv,
            Scheme.homOfLE_ι_assoc, complSupportComapIso_inv_comp_ι]
      have hmor := (congrArg (· ≫ (complSupportComapIso σ I).hom) h).trans (Iso.inv_hom_id _)
      rw [pullbackTransport_congr hmor _ _ (Category.id_comp _) (Category.id_comp _),
        pullbackTransport_id_map]
      simp only [flatHomOn, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)

@[simp] lemma reverseReverseIso_hom_app_hom (E : RelativeDifferenceConnection σ.hom I) :
    ((reverseReverseIso σ I).hom.app E).hom.hom =
      eqToHom (by
        simp only [Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) :=
  natIsoOfFlatHomOn_hom_app_hom ..

@[simp] lemma reverseReverseIso_inv_app_hom (E : RelativeDifferenceConnection σ.hom I) :
    ((reverseReverseIso σ I).inv.app E).hom.hom =
      eqToHom (by
        simp only [Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) :=
  natIsoOfFlatHomOn_inv_app_hom ..

private def reverseCounitIso :
    ((reverse σ.symm (I.comap σ.inv) ⋙ enlarge σ.hom (by simp)) ⋙ reverse σ I) ≅
      𝟭 (RelativeDifferenceConnection σ.inv (I.comap σ.inv)) :=
  let J := I.comap σ.inv
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (reverse σ.symm J)
      (reverseEnlargeIso σ (I' := I) (I := J.comap σ.hom) (by simp [J])) ≪≫
    reverseReverseIso σ.symm J

private lemma reverseCounitIso_hom_app_hom
    (E : RelativeDifferenceConnection σ.inv (I.comap σ.inv)) :
    ((reverseCounitIso σ I).hom.app E).hom.hom =
      eqToHom (by simp only [
        Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) := by
  simp [reverseCounitIso]

private lemma reverseCounitIso_inv_app_hom
    (E : RelativeDifferenceConnection σ.inv (I.comap σ.inv)) :
    ((reverseCounitIso σ I).inv.app E).hom.hom =
      eqToHom (by simp only [
        Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) := by
  simp [reverseCounitIso]

/-- Reversal is an equivalence of categories with quasi-inverse given by reversing back and
identifying the double pullback by `comap_inv_comap_hom`. -/
def reverseEquivalence :
    RelativeDifferenceConnection σ.hom I ≌ RelativeDifferenceConnection σ.inv (I.comap σ.inv) where
  functor := reverse σ I
  inverse := reverse σ.symm (I.comap σ.inv) ⋙
    enlarge σ.hom (by simp)
  unitIso := (reverseReverseIso σ I).symm
  counitIso := reverseCounitIso σ I
  functor_unitIso_comp E := hom_ext (by
    have hcomp : ∀ {A B : FiniteLocallyFreeSheaf X} (p : A = B) (q : B = A),
        eqToHom p ≫ eqToHom q = 𝟙 A := by rintro _ _ rfl _; simp
    rw [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, reverse_map_hom,
      Iso.symm_hom, reverseReverseIso, natIsoOfFlatHomOn_inv_app_hom,
      reverseCounitIso_hom_app_hom]
    exact hcomp _ _)

@[simp] lemma reverseEquivalence_functor : (reverseEquivalence σ I).functor = reverse σ I := (rfl)

@[simp] lemma reverseEquivalence_inverse : (reverseEquivalence σ I).inverse =
    reverse σ.symm (I.comap σ.inv) ⋙ enlarge σ.hom (by simp) :=
  (rfl)

@[simp] lemma reverseEquivalence_unitIso_hom_app_hom (E : RelativeDifferenceConnection σ.hom I) :
    ((reverseEquivalence σ I).unitIso.hom.app E).hom.hom =
      eqToHom (by simp only [reverseEquivalence_functor, reverseEquivalence_inverse,
        Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) := by
  simpa only [reverseEquivalence, Iso.symm_hom] using reverseReverseIso_inv_app_hom σ I E

@[simp] lemma reverseEquivalence_unitIso_inv_app_hom (E : RelativeDifferenceConnection σ.hom I) :
    ((reverseEquivalence σ I).unitIso.inv.app E).hom.hom =
      eqToHom (by simp only [reverseEquivalence_functor, reverseEquivalence_inverse,
        Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) := by
  simpa only [reverseEquivalence, Iso.symm_inv] using reverseReverseIso_hom_app_hom σ I E

@[simp] lemma reverseEquivalence_counitIso_hom_app_hom
    (E : RelativeDifferenceConnection σ.inv (I.comap σ.inv)) :
    ((reverseEquivalence σ I).counitIso.hom.app E).hom.hom =
      eqToHom (by simp only [reverseEquivalence_functor, reverseEquivalence_inverse,
        Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) := by
  exact reverseCounitIso_hom_app_hom ..

@[simp] lemma reverseEquivalence_counitIso_inv_app_hom
    (E : RelativeDifferenceConnection σ.inv (I.comap σ.inv)) :
    ((reverseEquivalence σ I).counitIso.inv.app E).hom.hom =
      eqToHom (by simp only [reverseEquivalence_functor, reverseEquivalence_inverse,
        Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) := by
  exact reverseCounitIso_inv_app_hom ..

instance reverse_isEquivalence : (reverse σ I).IsEquivalence :=
  (reverseEquivalence σ I).isEquivalence_functor

end Equivalence

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
