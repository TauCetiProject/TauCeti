/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.VectorBundle.Transport
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Reversal of relative difference connections

Let `X` be a scheme with an automorphism `σ : X ≅ X` and an ideal sheaf `I : X.IdealSheafData`
defining the pole locus `D = V(I)`. Writing `τ = σ.inv`, the *reversal* of a relative difference
connection `(E, A)` on `(X, σ, I)` is the relative difference connection `(E, τ^*(A⁻¹))` on
`(X, τ, I.comap τ)`, whose pole support is `σ(Supp D)`
(`AlgebraicGeometry.Scheme.IdealSheafData.coe_support_comap_inv`).

This file constructs:
* the flat presentation `flatIso` of a connection isomorphism as `U.ι^* E ≅ (U.ι ≫ σ)^* E` and
  its compatibility with `enlarge`;
* the reversal functor `reverse σ I` (acting identically on underlying sheaf morphisms), showing
  that it is faithful, full, additive, and an equivalence of categories;
* the involutive isomorphism `reverseReverseIso` and equivalence `reverseEquivalence`;
* natural compatibility with divisor enlargement (`reverseEnlargeIso`).

Compatibility of reversal with equivariant pullback, base change, and marked connection groupoids
is left to a follow-up.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf

universe u

noncomputable section

section FlatIso

variable {X : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}

private lemma enlarge_comp_forget {I' : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl) :
    enlarge σ h ⋙ forget σ I' = forget σ I := (rfl)

private lemma eqToHom_obj_hom {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (p : A = B) :
    (eqToHom p).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj p) := by
  subst p; rfl

/-- The flat presentation `U.ι^* E ≅ (U.ι ≫ σ)^* E` of a connection isomorphism. -/
def flatIso (E : RelativeDifferenceConnection σ I) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj E.sheaf ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj E.sheaf :=
  E.iso ≪≫ (pullbackComp (Scheme.Opens.ι I.support.compl) σ).app E.sheaf

@[simp] lemma flatIso_hom (E : RelativeDifferenceConnection σ I) :
    (flatIso E).hom =
      E.iso.hom ≫ (pullbackComp (Scheme.Opens.ι I.support.compl) σ).hom.app E.sheaf := (rfl)

@[simp] lemma flatIso_inv (E : RelativeDifferenceConnection σ I) :
    (flatIso E).inv =
      (pullbackComp (Scheme.Opens.ι I.support.compl) σ).inv.app E.sheaf ≫ E.iso.inv := (rfl)

/-- Flat presentation of an enlarged connection is the transport of the original along the open
inclusion. -/
lemma flatIso_enlarge_hom {I' : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (flatIso ((enlarge σ h).obj E)).hom =
      pullbackTransport (X.homOfLE h) (X.homOfLE_ι h)
        (by rw [← Category.assoc, X.homOfLE_ι]) (flatIso E).hom := by
  apply ObjectProperty.hom_ext
  rw [flatIso_hom, enlarge_obj_iso]
  change ((enlargeIso σ h E).hom ≫
      (pullbackComp (Scheme.Opens.ι I'.support.compl) σ).hom.app E.sheaf).hom = _
  simp only [flatIso_hom, enlargeIso_hom, pullbackTransport_hom,
    ObjectProperty.FullSubcategory.comp_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_obj_hom,
    pullbackComp_app_hom_hom, pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    Functor.map_comp, NatTrans.comp_app, Functor.comp_obj, Scheme.Modules.pullbackCongr,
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
lemma flatIso_enlarge_inv {I' : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (flatIso ((enlarge σ h).obj E)).inv =
      pullbackTransport (X.homOfLE h)
        (by rw [← Category.assoc, X.homOfLE_ι]) (X.homOfLE_ι h) (flatIso E).inv := by
  have heq : flatIso ((enlarge σ h).obj E) =
      pullbackTransportIso (X.homOfLE h) (X.homOfLE_ι h)
        (by rw [← Category.assoc, X.homOfLE_ι]) (flatIso E) :=
    Iso.ext ((flatIso_enlarge_hom h E).trans (pullbackTransportIso_hom ..).symm)
  exact (congrArg Iso.inv heq).trans (pullbackTransportIso_inv ..)

private abbrev flatHomOn {E : RelativeDifferenceConnection σ I} {S : FiniteLocallyFreeSheaf X}
    (hS : E.sheaf = S) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj S ⟶
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj S :=
  eqToHom (congrArg
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj hS.symm) ≫
    (flatIso E).hom ≫
    eqToHom (congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj hS)

private abbrev flatInvOn {E : RelativeDifferenceConnection σ I} {S : FiniteLocallyFreeSheaf X}
    (hS : E.sheaf = S) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj S ⟶
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj S :=
  eqToHom (congrArg
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl ≫ σ)).obj hS.symm) ≫
    (flatIso E).inv ≫
    eqToHom (congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj hS)

private lemma flatHomOn_enlarge {I' : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) {S : FiniteLocallyFreeSheaf X} (hS : E.sheaf = S) :
    flatHomOn (E := (enlarge σ h).obj E) ((enlarge_obj_sheaf σ h E).trans hS) =
      pullbackTransport (X.homOfLE h) (X.homOfLE_ι h)
        (by rw [← Category.assoc, X.homOfLE_ι]) (flatHomOn hS) := by
  subst hS
  simp only [flatHomOn, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact flatIso_enlarge_hom h E

private lemma flatInvOn_enlarge {I' : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) {S : FiniteLocallyFreeSheaf X} (hS : E.sheaf = S) :
    flatInvOn (E := (enlarge σ h).obj E) ((enlarge_obj_sheaf σ h E).trans hS) =
      pullbackTransport (X.homOfLE h) (by rw [← Category.assoc, X.homOfLE_ι])
        (X.homOfLE_ι h) (flatInvOn hS) := by
  subst hS
  simp only [flatInvOn, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact flatIso_enlarge_inv h E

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
  rw [Category.assoc, hnat, ← Category.assoc, ← flatIso_hom]
  simpa [flatHomOn, flatIso_hom, eqToHom_map, Category.assoc] using h'

private def natIsoOfFlatHomOn {C : Type*} [Category* C]
    {F G : C ⥤ RelativeDifferenceConnection σ I}
    (hFG : F ⋙ forget σ I = G ⋙ forget σ I) {S : C → FiniteLocallyFreeSheaf X}
    (hF : ∀ E, (F.obj E).sheaf = S E) (hG : ∀ E, (G.obj E).sheaf = S E)
    (hflat : ∀ E, flatHomOn (hF E) = flatHomOn (hG E)) : F ≅ G :=
  NatIso.ofComponents (fun E ↦
    { hom := homMk (eqToHom ((hF E).trans (hG E).symm))
        (comm_eqToHom_of_flatHomOn (hF E) (hG E) (hflat E))
      inv := homMk (eqToHom ((hG E).trans (hF E).symm))
        (comm_eqToHom_of_flatHomOn (hG E) (hF E) (hflat E).symm)
      hom_inv_id := hom_ext (by simp)
      inv_hom_id := hom_ext (by simp) })
    (fun {E₁ E₂} f ↦ hom_ext (by
      have hnat := (eqToIso hFG).hom.naturality f
      simp only [Functor.comp_obj, Functor.comp_map, forget_map, eqToIso.hom,
        eqToHom_app] at hnat
      exact hnat))

private lemma natIsoOfFlatHomOn_hom_app_hom {C : Type*} [Category* C]
    {F G : C ⥤ RelativeDifferenceConnection σ I}
    (hFG : F ⋙ forget σ I = G ⋙ forget σ I) {S : C → FiniteLocallyFreeSheaf X}
    (hF : ∀ E, (F.obj E).sheaf = S E) (hG : ∀ E, (G.obj E).sheaf = S E) (hflat) (E : C) :
    ((natIsoOfFlatHomOn hFG hF hG hflat).hom.app E).hom.hom =
      eqToHom ((hF E).trans (hG E).symm) := by
  simp only [natIsoOfFlatHomOn, NatIso.ofComponents_hom_app, homMk_hom_hom]

private lemma natIsoOfFlatHomOn_inv_app_hom {C : Type*} [Category* C]
    {F G : C ⥤ RelativeDifferenceConnection σ I}
    (hFG : F ⋙ forget σ I = G ⋙ forget σ I) {S : C → FiniteLocallyFreeSheaf X}
    (hF : ∀ E, (F.obj E).sheaf = S E) (hG : ∀ E, (G.obj E).sheaf = S E) (hflat) (E : C) :
    ((natIsoOfFlatHomOn hFG hF hG hflat).inv.app E).hom.hom =
      eqToHom ((hG E).trans (hF E).symm) := by
  simp only [natIsoOfFlatHomOn, NatIso.ofComponents_inv_app, homMk_hom_hom]

end FlatIso

section Reversal

variable {X : Scheme.{u}} (σ : X ≅ X) (I : X.IdealSheafData)

/-- The automorphism `σ.inv` restricts to an isomorphism between the complements of
`V(I.comap σ.inv)` and `V(I)`. -/
def reverseOpenIso :
    Scheme.Opens.toScheme (I.comap σ.inv).support.compl ≅ Scheme.Opens.toScheme I.support.compl
  where
  hom := σ.inv.resLE I.support.compl (I.comap σ.inv).support.compl (I.compl_support_comap σ.inv).le
  inv := σ.hom.resLE (I.comap σ.inv).support.compl I.support.compl (by
    rw [I.compl_support_comap σ.inv]
    intro x hx
    change σ.inv.base (σ.hom.base x) ∈ I.support.compl
    rwa [show σ.inv.base (σ.hom.base x) = x from congrArg (fun f : X ⟶ X ↦ f.base x) σ.hom_inv_id])
  hom_inv_id := (cancel_mono (Scheme.Opens.ι (I.comap σ.inv).support.compl)).mp <| by
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc, σ.inv_hom_id,
      Category.comp_id, Category.id_comp]
  inv_hom_id := (cancel_mono (Scheme.Opens.ι I.support.compl)).mp <| by
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc, σ.hom_inv_id,
      Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)] lemma reverseOpenIso_hom_comp_ι :
    (reverseOpenIso σ I).hom ≫ Scheme.Opens.ι I.support.compl =
      Scheme.Opens.ι (I.comap σ.inv).support.compl ≫ σ.inv := Scheme.Hom.resLE_comp_ι _ _

@[reassoc (attr := simp)] lemma reverseOpenIso_inv_comp_ι :
    (reverseOpenIso σ I).inv ≫ Scheme.Opens.ι (I.comap σ.inv).support.compl =
      Scheme.Opens.ι I.support.compl ≫ σ.hom := Scheme.Hom.resLE_comp_ι _ _

/-- The connection isomorphism `τ^*(A⁻¹)` of the reversed connection on
`(X, σ.inv, I.comap σ.inv)`. -/
def reverseIso (E : RelativeDifferenceConnection σ.hom I) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)).obj E.sheaf ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ.inv).obj E.sheaf) :=
  let sqτ : CommSq (reverseOpenIso σ I).hom (Scheme.Opens.ι (I.comap σ.inv).support.compl)
      (Scheme.Opens.ι I.support.compl) σ.inv := ⟨reverseOpenIso_hom_comp_ι σ I⟩
  (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)).mapIso
      ((pullbackCompIsoId σ.inv_hom_id).symm.app E.sheaf) ≪≫
    (pullbackCompIsoOfCommSq sqτ).symm.app ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.sheaf) ≪≫
    (FiniteLocallyFreeSheaf.pullback (reverseOpenIso σ I).hom).mapIso E.iso.symm ≪≫
    (pullbackCompIsoOfCommSq sqτ).app E.sheaf

/-- Explicit formula for the forward arrow of `reverseIso`. -/
lemma reverseIso_hom (E : RelativeDifferenceConnection σ.hom I) :
    let sqτ : CommSq (reverseOpenIso σ I).hom (Scheme.Opens.ι (I.comap σ.inv).support.compl)
        (Scheme.Opens.ι I.support.compl) σ.inv := ⟨reverseOpenIso_hom_comp_ι σ I⟩
    (reverseIso σ I E).hom =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap σ.inv).support.compl)).map
        ((pullbackCompIsoId σ.inv_hom_id).inv.app E.sheaf) ≫
      (pullbackCompIsoOfCommSq sqτ).inv.app ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (reverseOpenIso σ I).hom).map E.iso.inv ≫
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
  let τ := FiniteLocallyFreeSheaf.pullback (reverseOpenIso σ I).hom
  let sqτ : CommSq (reverseOpenIso σ I).hom (Scheme.Opens.ι (I.comap σ.inv).support.compl)
      (Scheme.Opens.ι I.support.compl) σ.inv := ⟨reverseOpenIso_hom_comp_ι σ I⟩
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
lemma reverse_comp_forget : reverse σ I ⋙ forget σ.inv (I.comap σ.inv) = forget σ.hom I := (rfl)

instance reverse_faithful : (reverse σ I).Faithful where
  map_injective h := hom_ext (congrArg (fun f ↦ f.hom.hom) h)

instance reverse_full : (reverse σ I).Full where
  map_surjective g := ⟨homMk g.hom.hom ((reverse_comm_iff σ I g.hom.hom).mp (by
    have h := comm g; rw [reverse_obj_iso, reverse_obj_iso] at h; exact h)), hom_ext rfl⟩

instance reverse_additive : (reverse σ I).Additive where
  map_add := hom_ext rfl

private lemma flatIso_reverse_left (M : X.Modules) :
    let τ := (reverseOpenIso σ I).hom
    let U := Scheme.Opens.ι I.support.compl
    let V := Scheme.Opens.ι (I.comap σ.inv).support.compl
    have hτ : τ ≫ U = V ≫ σ.inv := reverseOpenIso_hom_comp_ι σ I
    (Scheme.Modules.pullback V).map ((Scheme.Modules.pullbackCompIsoId σ.inv_hom_id).inv.app M) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hτ⟩).inv.app
        ((Scheme.Modules.pullback σ.hom).obj M) ≫
      (Scheme.Modules.pullback τ).map ((Scheme.Modules.pullbackComp U σ.hom).hom.app M) =
      (Scheme.Modules.pullbackCongr
        (by rw [← Category.assoc, hτ, Category.assoc, σ.inv_hom_id, Category.comp_id])).inv.app M ≫
      (Scheme.Modules.pullbackComp τ (U ≫ σ.hom)).inv.app M := by
  intro τ U V hτ
  have hw : τ ≫ U ≫ σ.hom = V := by
    rw [← Category.assoc, hτ, Category.assoc, σ.inv_hom_id, Category.comp_id]
  let lhs := (Scheme.Modules.pullback V).mapIso
      ((Scheme.Modules.pullbackCompIsoId σ.inv_hom_id).symm.app M) ≪≫
    (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hτ⟩).symm.app
      ((Scheme.Modules.pullback σ.hom).obj M) ≪≫
    (Scheme.Modules.pullback τ).mapIso ((Scheme.Modules.pullbackComp U σ.hom).app M)
  let rhs := (Scheme.Modules.pullbackCongr hw).symm.app M ≪≫
    (Scheme.Modules.pullbackComp τ (U ≫ σ.hom)).symm.app M
  suffices hinv : rhs.inv = lhs.inv from
    congrArg Iso.inv (Iso.ext hinv.symm : lhs.symm = rhs.symm)
  simp only [lhs, rhs, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv,
    Scheme.Modules.pullbackCompIsoId_hom_app, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app,
    Functor.map_comp, Category.assoc]
  rw [← Scheme.Modules.pullbackComp_id_hom V M]
  apply (cancel_epi ((Scheme.Modules.pullback τ).map
    ((Scheme.Modules.pullbackComp U σ.hom).hom.app M))).mp
  have h1 := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
    τ U σ.hom M
  rw [reassoc_of% h1, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  congr 1
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Iso.inv_hom_id_app_assoc,
    Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

/-- The flat presentation of the reversed connection is the transport of the inverse flat
presentation along `reverseOpenIso σ I`. -/
lemma flatIso_reverse_hom (E : RelativeDifferenceConnection σ.hom I) :
    (flatIso ((reverse σ I).obj E)).hom =
      pullbackTransport (reverseOpenIso σ I).hom
        (by rw [← Category.assoc, reverseOpenIso_hom_comp_ι, Category.assoc, σ.inv_hom_id,
          Category.comp_id])
        (reverseOpenIso_hom_comp_ι σ I) (flatIso E).inv := by
  let τ := (reverseOpenIso σ I).hom
  let U := Scheme.Opens.ι I.support.compl
  let V := Scheme.Opens.ι (I.comap σ.inv).support.compl
  have hτ : τ ≫ U = V ≫ σ.inv := reverseOpenIso_hom_comp_ι σ I
  apply ObjectProperty.hom_ext
  rw [flatIso_hom, reverse_obj_iso]
  change ((reverseIso σ I E).hom ≫ (pullbackComp V σ.inv).hom.app E.sheaf).hom = _
  simp only [flatIso_inv, reverseIso_hom, pullbackTransport_hom,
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
      rw [← Category.assoc, ← flatIso_reverse_left σ I E.sheaf.obj]
      simp only [Category.assoc]
      rw [← Functor.map_comp, Iso.hom_inv_id_app]
      dsimp only [Functor.comp_obj]
      simp only [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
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
lemma flatIso_reverse_inv (E : RelativeDifferenceConnection σ.hom I) :
    (flatIso ((reverse σ I).obj E)).inv =
      pullbackTransport (reverseOpenIso σ I).hom
        (reverseOpenIso_hom_comp_ι σ I)
        (by rw [← Category.assoc, reverseOpenIso_hom_comp_ι, Category.assoc, σ.inv_hom_id,
          Category.comp_id])
        (flatIso E).hom := by
  have heq : flatIso ((reverse σ I).obj E) =
      pullbackTransportIso (reverseOpenIso σ I).hom
        (by rw [← Category.assoc, reverseOpenIso_hom_comp_ι, Category.assoc, σ.inv_hom_id,
          Category.comp_id])
        (reverseOpenIso_hom_comp_ι σ I) (flatIso E).symm :=
    Iso.ext ((flatIso_reverse_hom σ I E).trans
      (pullbackTransportIso_hom (reverseOpenIso σ I).hom _ _ (flatIso E).symm).symm)
  exact (congrArg Iso.inv heq).trans (pullbackTransportIso_inv ..)

private lemma flatHomOn_reverse (E : RelativeDifferenceConnection σ.hom I)
    {S : FiniteLocallyFreeSheaf X} (hS : E.sheaf = S) :
    flatHomOn (E := (reverse σ I).obj E) ((reverse_obj_sheaf σ I E).trans hS) =
      pullbackTransport (reverseOpenIso σ I).hom
        (by rw [reverseOpenIso_hom_comp_ι_assoc, σ.inv_hom_id, Category.comp_id])
        (reverseOpenIso_hom_comp_ι σ I) (flatInvOn hS) := by
  subst hS
  simp only [flatHomOn, flatInvOn, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact flatIso_reverse_hom σ I E

private lemma flatInvOn_reverse (E : RelativeDifferenceConnection σ.hom I)
    {S : FiniteLocallyFreeSheaf X} (hS : E.sheaf = S) :
    flatInvOn (E := (reverse σ I).obj E) ((reverse_obj_sheaf σ I E).trans hS) =
      pullbackTransport (reverseOpenIso σ I).hom (reverseOpenIso_hom_comp_ι σ I)
        (by rw [reverseOpenIso_hom_comp_ι_assoc, σ.inv_hom_id, Category.comp_id])
        (flatHomOn hS) := by
  subst hS
  simp only [flatHomOn, flatInvOn, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact flatIso_reverse_inv σ I E

end Reversal

section Equivalence

variable {X : Scheme.{u}} (σ : X ≅ X) (I : X.IdealSheafData)

/-- Double pullback along `σ.inv` and `σ.hom` preserves the pole complement. -/
lemma compl_support_comap_inv_comap_hom_le :
    I.support.compl ≤ ((I.comap σ.inv).comap σ.hom).support.compl := by
  rw [← Scheme.IdealSheafData.comap_comp, σ.hom_inv_id, Scheme.IdealSheafData.comap_id]

private lemma reverseReverse_comp_forget :
    (reverse σ I ⋙ reverse σ.symm (I.comap σ.inv) ⋙
      enlarge σ.hom (compl_support_comap_inv_comap_hom_le σ I)) ⋙ forget σ.hom I =
    forget σ.hom I := by
  rw [Functor.assoc, Functor.assoc, enlarge_comp_forget,
    show reverse σ.symm (I.comap σ.inv) ⋙ forget σ.hom ((I.comap σ.inv).comap σ.symm.inv) =
      forget σ.inv (I.comap σ.inv) from reverse_comp_forget σ.symm (I.comap σ.inv),
    reverse_comp_forget]

private lemma reverseEnlargeReverse_comp_forget :
    ((reverse σ.symm (I.comap σ.inv) ⋙ enlarge σ.hom (compl_support_comap_inv_comap_hom_le σ I)) ⋙
      reverse σ I) ⋙ forget σ.inv (I.comap σ.inv) =
    forget σ.inv (I.comap σ.inv) := by
  rw [Functor.assoc, Functor.assoc, reverse_comp_forget, enlarge_comp_forget]
  exact reverse_comp_forget σ.symm (I.comap σ.inv)

/-- Reversing twice and enlarging back to `I` is naturally isomorphic to the identity functor. -/
def reverseReverseIso :
    reverse σ I ⋙ reverse σ.symm (I.comap σ.inv) ⋙
        enlarge σ.hom (compl_support_comap_inv_comap_hom_le σ I) ≅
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
      have hmor : (X.homOfLE (compl_support_comap_inv_comap_hom_le σ I) ≫
          (reverseOpenIso σ.symm (I.comap σ.inv)).hom) ≫ (reverseOpenIso σ I).hom =
          𝟙 (Scheme.Opens.toScheme I.support.compl) :=
        (cancel_mono (Scheme.Opens.ι I.support.compl)).mp <| by
          simp only [Category.assoc, reverseOpenIso_hom_comp_ι, Iso.symm_inv, Category.id_comp,
            reverseOpenIso_hom_comp_ι_assoc, Scheme.homOfLE_ι, σ.hom_inv_id, Category.comp_id]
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

/-- Reversal is an equivalence of categories with quasi-inverse given by reversing back and
enlarging along `compl_support_comap_inv_comap_hom_le`. -/
def reverseEquivalence :
    RelativeDifferenceConnection σ.hom I ≌ RelativeDifferenceConnection σ.inv (I.comap σ.inv) where
  functor := reverse σ I
  inverse := reverse σ.symm (I.comap σ.inv) ⋙
    enlarge σ.hom (compl_support_comap_inv_comap_hom_le σ I)
  unitIso := (reverseReverseIso σ I).symm
  counitIso := natIsoOfFlatHomOn (reverseEnlargeReverse_comp_forget σ I)
    (fun E ↦ (reverse_obj_sheaf ..).trans
      ((enlarge_obj_sheaf σ.hom _ _).trans (reverse_obj_sheaf ..)))
    (fun _ ↦ rfl) (fun E ↦ by
      have hE₁ : ((reverse σ.symm (I.comap σ.inv)).obj E).sheaf = E.sheaf :=
        reverse_obj_sheaf σ.symm (I.comap σ.inv) E
      have hE₂ : ((enlarge σ.hom (compl_support_comap_inv_comap_hom_le σ I)).obj
          ((reverse σ.symm (I.comap σ.inv)).obj E)).sheaf = E.sheaf :=
        (enlarge_obj_sheaf σ.hom _ _).trans hE₁
      dsimp only [Functor.comp_obj]
      rw [flatHomOn_reverse σ I _ hE₂, flatInvOn_enlarge (σ := σ.hom) _ _ hE₁,
        flatInvOn_reverse σ.symm (I.comap σ.inv) E rfl,
        pullbackTransport_comp_map, pullbackTransport_comp_map]
      have hmor : ((reverseOpenIso σ I).hom ≫
          X.homOfLE (compl_support_comap_inv_comap_hom_le σ I)) ≫
          (reverseOpenIso σ.symm (I.comap σ.inv)).hom =
          𝟙 (Scheme.Opens.toScheme (I.comap σ.inv).support.compl) :=
        (cancel_mono (Scheme.Opens.ι (I.comap σ.inv).support.compl)).mp <| by
          simp only [Category.assoc, reverseOpenIso_hom_comp_ι, Iso.symm_inv, Category.id_comp,
            Scheme.homOfLE_ι_assoc, reverseOpenIso_hom_comp_ι_assoc, σ.inv_hom_id, Category.comp_id]
      rw [pullbackTransport_congr hmor _ _ (Category.id_comp _) (Category.id_comp _),
        pullbackTransport_id_map]
      simp only [flatHomOn, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)
  functor_unitIso_comp E := hom_ext (by
    have hcomp : ∀ {A B : FiniteLocallyFreeSheaf X} (p : A = B) (q : B = A),
        eqToHom p ≫ eqToHom q = 𝟙 A := by rintro _ _ rfl _; simp
    rw [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, reverse_map_hom,
      Iso.symm_hom, reverseReverseIso, natIsoOfFlatHomOn_inv_app_hom,
      natIsoOfFlatHomOn_hom_app_hom]
    exact hcomp _ _)

@[simp] lemma reverseEquivalence_functor : (reverseEquivalence σ I).functor = reverse σ I := (rfl)

@[simp] lemma reverseEquivalence_inverse : (reverseEquivalence σ I).inverse =
    reverse σ.symm (I.comap σ.inv) ⋙ enlarge σ.hom (compl_support_comap_inv_comap_hom_le σ I) :=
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
  simp only [reverseEquivalence, natIsoOfFlatHomOn_hom_app_hom]

@[simp] lemma reverseEquivalence_counitIso_inv_app_hom
    (E : RelativeDifferenceConnection σ.inv (I.comap σ.inv)) :
    ((reverseEquivalence σ I).counitIso.inv.app E).hom.hom =
      eqToHom (by simp only [reverseEquivalence_functor, reverseEquivalence_inverse,
        Functor.comp_obj, Functor.id_obj, enlarge_obj_sheaf, reverse_obj_sheaf]) := by
  simp only [reverseEquivalence, natIsoOfFlatHomOn_inv_app_hom]

instance reverse_isEquivalence : (reverse σ I).IsEquivalence :=
  (reverseEquivalence σ I).isEquivalence_functor

end Equivalence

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
      have hmor : (reverseOpenIso σ I').hom ≫ X.homOfLE h =
          X.homOfLE (by rw [I'.compl_support_comap σ.inv, I.compl_support_comap σ.inv]
                        exact fun _ hx ↦ h hx) ≫ (reverseOpenIso σ I).hom :=
        (cancel_mono (Scheme.Opens.ι I.support.compl)).mp <| by
          simp only [Category.assoc, Scheme.homOfLE_ι, reverseOpenIso_hom_comp_ι,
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

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
