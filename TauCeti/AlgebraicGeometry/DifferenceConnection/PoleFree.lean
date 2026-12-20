/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TopComplement
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Pole-free relative difference connections

For the unit ideal the connection is defined everywhere. Its global isomorphism
describes horizontal morphisms and transport along equivariant scheme morphisms.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf

section Top

variable {X : Scheme.{u}} {σ : X ⟶ X}

/-- The global connection isomorphism `E ≅ σ^* E` of a pole-free relative difference connection. -/
def globalIso (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    E.sheaf ≅ (FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf :=
  (pullbackTopComplCompInv X).symm.app E.sheaf ≪≫
    (FiniteLocallyFreeSheaf.pullback (topComplIso X).inv).mapIso E.iso ≪≫
    (pullbackTopComplCompInv X).app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)

/-- Construct a pole-free relative difference connection from a finite locally free sheaf `E` and
a global isomorphism `A : E ≅ σ^* E`. -/
abbrev ofGlobalIso (E : FiniteLocallyFreeSheaf X)
    (A : E ≅ (FiniteLocallyFreeSheaf.pullback σ).obj E) :
    RelativeDifferenceConnection σ (⊤ : X.IdealSheafData) :=
  mk E ((FiniteLocallyFreeSheaf.pullback
    (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)).mapIso A)

@[simp]
lemma globalIso_ofGlobalIso (E : FiniteLocallyFreeSheaf X)
    (A : E ≅ (FiniteLocallyFreeSheaf.pullback σ).obj E) :
    globalIso (ofGlobalIso E A) = A := by
  ext1
  simp only [globalIso, ofGlobalIso, mk_iso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  exact NatIso.naturality_1 (pullbackTopComplCompInv X) A.hom

/-- A sheaf map between pole-free connections is horizontal iff it intertwines their global
connection isomorphisms. -/
lemma comm_globalIso_iff {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (f : E.sheaf ⟶ F.sheaf) :
    E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map f = f ≫ F.globalIso.hom ↔
    E.iso.hom ≫ (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ).map f) =
      (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)).map f ≫ F.iso.hom := by
  let j := FiniteLocallyFreeSheaf.pullback (topComplIso X).inv
  have : j.Faithful := Functor.Faithful.of_comp_iso (pullbackTopComplInvComp X)
  have hc := NatIso.naturality_conj_iff (pullbackTopComplCompInv X).symm
    (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (pullbackTopComplCompInv X))
    (j.map E.iso.hom) (j.map F.iso.hom) f
  simp only [Functor.comp_map, Functor.id_map] at hc
  refine hc.trans ?_
  rw [← j.map_comp, ← j.map_comp, j.map_injective.eq_iff]

/-- The underlying morphism of a horizontal map between pole-free connections intertwines their
global connection isomorphisms. -/
@[reassoc (attr := simp)]
lemma comm_globalIso {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)} (f : E ⟶ F) :
    E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map f.hom.hom =
      f.hom.hom ≫ F.globalIso.hom :=
  (comm_globalIso_iff f.hom.hom).mpr (comm f)

/-- Construct a horizontal morphism between pole-free connections from a sheaf map intertwining
their global connection isomorphisms. -/
abbrev homMkOfGlobalIso {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (f : E.sheaf ⟶ F.sheaf)
    (h : E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map f = f ≫ F.globalIso.hom) :
    E ⟶ F :=
  homMk f ((comm_globalIso_iff f).mp h)

/-- Construct an isomorphism between pole-free connections from a sheaf isomorphism whose forward
map intertwines their global connection isomorphisms. -/
def isoMkOfGlobalIso {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (e : E.sheaf ≅ F.sheaf)
    (h : E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map e.hom =
      e.hom ≫ F.globalIso.hom) :
    E ≅ F :=
  ObjectProperty.isoMk _ (Inserter.mkIso e (by
    simpa only [iso_hom, Functor.comp_map] using ((comm_globalIso_iff e.hom).mp h).symm))

@[simp]
lemma isoMkOfGlobalIso_hom_hom_hom {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (e : E.sheaf ≅ F.sheaf) (h) :
    (isoMkOfGlobalIso e h).hom.hom.hom = e.hom := (rfl)

@[simp]
lemma isoMkOfGlobalIso_inv_hom_hom {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (e : E.sheaf ≅ F.sheaf) (h) :
    (isoMkOfGlobalIso e h).inv.hom.hom = e.inv := (rfl)

/-- Recover a pole-free connection from its global connection isomorphism. -/
def ofGlobalIsoGlobalIso (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ofGlobalIso E.sheaf E.globalIso ≅ E :=
  isoMkOfGlobalIso (Iso.refl _) (by
    rw [globalIso_ofGlobalIso, Iso.refl_hom, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp])

@[simp] lemma ofGlobalIsoGlobalIso_hom_hom_hom
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    (ofGlobalIsoGlobalIso E).hom.hom.hom = 𝟙 E.sheaf := (rfl)

@[simp] lemma ofGlobalIsoGlobalIso_inv_hom_hom
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    (ofGlobalIsoGlobalIso E).inv.hom.hom = 𝟙 E.sheaf := (rfl)

@[simp]
lemma iso_eq_mapIso_globalIso (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    E.iso = (FiniteLocallyFreeSheaf.pullback
      (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)).mapIso E.globalIso := by
  have hc := comm (ofGlobalIsoGlobalIso E).hom
  rw [ofGlobalIsoGlobalIso, isoMkOfGlobalIso_hom_hom_hom, Iso.refl_hom,
    CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp] at hc
  apply Iso.ext
  simpa only [ofGlobalIso, mk_iso] using hc.symm

-- Exposed so object projections reduce in dependent globalIso and map statements below.
/-- Pullback of pole-free relative difference connections along an equivariant morphism
`h : X' ⟶ X` with `h ≫ σ = σ' ≫ h`. -/
@[expose]
def pullbackTop {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) :
    RelativeDifferenceConnection σ (⊤ : X.IdealSheafData) ⥤
      RelativeDifferenceConnection σ' (⊤ : X'.IdealSheafData) :=
  pullback h hcomm ⊤ ⋙ enlarge σ' (by rw [Scheme.IdealSheafData.comap_top])

private lemma pullback_top_iso_hom {X' : Scheme.{u}} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hc : h ≫ σ = σ' ≫ h) (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullback h hc ⊤).obj E).iso.hom =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι
        ((⊤ : X.IdealSheafData).comap h).support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback h).mapIso E.globalIso ≪≫
          (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (CommSq.mk hc)).app E.sheaf).hom := by
  let I : X.IdealSheafData := ⊤
  let c := (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
    ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).symm
  have hn := c.hom.naturality E.globalIso.hom
  dsimp only [Functor.comp_map] at hn
  rw [pullback_obj_iso, pullbackIso_hom, E.iso_eq_mapIso_globalIso, Functor.mapIso_hom,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    pullbackCompIsoOfCommSq_inv_eq_flip]
  refine Eq.trans ?_ ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι
    (I.comap h).support.compl)).map_comp _ _).symm
  rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app_assoc]
  rfl

@[simp]
lemma pullbackTop_obj_sheaf {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTop h hcomm).obj E).sheaf = (FiniteLocallyFreeSheaf.pullback h).obj E.sheaf := (rfl)

@[simp]
lemma pullbackTop_obj_globalIso {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTop h hcomm).obj E).globalIso =
      (FiniteLocallyFreeSheaf.pullback h).mapIso E.globalIso ≪≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (CommSq.mk hcomm)).app E.sheaf := by
  let I := (⊤ : X.IdealSheafData).comap h
  have hl : (⊤ : X'.IdealSheafData).support.compl ≤ I.support.compl := by
    rw [show I = ⊤ from Scheme.IdealSheafData.comap_top h]
  let c := (eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
    (X'.homOfLE_ι hl))).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackComp (X'.homOfLE hl) (Scheme.Opens.ι I.support.compl)).symm
  let j := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (⊤ : X'.IdealSheafData).support.compl)
  have : j.Faithful := Functor.Faithful.of_comp_iso (pullbackTopComplCompInv X')
  have hn := c.hom.naturality ((FiniteLocallyFreeSheaf.pullback h).mapIso E.globalIso ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (CommSq.mk hcomm)).app E.sheaf).hom
  dsimp only [Functor.comp_map] at hn
  apply Iso.ext
  apply j.map_injective
  change (j.mapIso ((pullbackTop h hcomm).obj E).globalIso).hom = _
  unfold j
  rw [← iso_eq_mapIso_globalIso]
  dsimp only [pullbackTop, Functor.comp_obj]
  rw [enlarge_obj_iso, enlargeIso_hom, pullback_top_iso_hom, ← Category.assoc]
  -- The restricted maps have the same source by enlarge_obj_sheaf and pullback_obj_sheaf.
  erw [← hn, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rfl

@[simp]
lemma pullbackTop_map_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (f : E ⟶ F) :
    ((pullbackTop h hcomm).map f).hom.hom = (FiniteLocallyFreeSheaf.pullback h).map f.hom.hom :=
  (rfl)

/-- Pulling back a pole-free connection along the identity morphism is naturally isomorphic to
the identity functor. -/
def pullbackTopId {X : Scheme.{u}} (σ : X ⟶ X) :
    pullbackTop (𝟙 X) (by simp : 𝟙 X ≫ σ = σ ≫ 𝟙 X) ≅
      𝟭 (RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :=
  NatIso.ofComponents
    (fun E ↦ isoMkOfGlobalIso ((FiniteLocallyFreeSheaf.pullbackId X).app E.sheaf) <| by
      apply ObjectProperty.hom_ext
      have hnat := (Scheme.Modules.pullbackId X).hom.naturality
        (E.globalIso.hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf))
      simp only [Functor.id_map, Functor.map_comp, eqToHom_map, Category.assoc] at hnat
      have hmid := Scheme.Modules.pullbackCompIsoOfCommSq_id_hom_app_comp_pullbackId σ E.sheaf.obj
      dsimp only [Functor.id_obj]
      simp only [pullbackTop_obj_globalIso]
      dsimp only [pullbackTop, Functor.comp_obj, enlarge, pullback]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
        pullbackCompIsoOfCommSq_hom_app_hom, pullbackId_app_hom_hom, Functor.map_comp, eqToHom_map,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hmid]
      have h := congrArg
        (fun k : (Scheme.Modules.pullback (𝟙 X)).obj E.sheaf.obj ⟶
            (Scheme.Modules.pullback σ).obj E.sheaf.obj ↦
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 X) E.sheaf) ≫ k ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf).symm) hnat
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h
      exact h)
    fun f ↦ hom_ext ((FiniteLocallyFreeSheaf.pullbackId X).hom.naturality f.hom.hom)

/-- Pulling back a pole-free connection along a composite of equivariant morphisms agrees with
successive pullback. -/
def pullbackTopComp {X₁ X₂ X₃ : Scheme.{u}} {σ₁ : X₁ ⟶ X₁} {σ₂ : X₂ ⟶ X₂} {σ₃ : X₃ ⟶ X₃}
    (h₁ : X₁ ⟶ X₂) (h₂ : X₂ ⟶ X₃) (hc₁ : h₁ ≫ σ₂ = σ₁ ≫ h₁) (hc₂ : h₂ ≫ σ₃ = σ₂ ≫ h₂) :
    pullbackTop h₂ hc₂ ⋙ pullbackTop h₁ hc₁ ≅
      pullbackTop (h₁ ≫ h₂) ((CommSq.mk hc₁).horiz_comp (CommSq.mk hc₂)).w :=
  NatIso.ofComponents
    (fun E ↦ isoMkOfGlobalIso ((FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).app E.sheaf) <| by
      apply ObjectProperty.hom_ext
      have hmid := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_comp_pullbackComp
        (CommSq.mk hc₁) (CommSq.mk hc₂) E.sheaf.obj
      have hnat := (Scheme.Modules.pullbackComp h₁ h₂).hom.naturality
        (E.globalIso.hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ₃ E.sheaf))
      simp only [Functor.comp_map, Functor.map_comp, eqToHom_map, Category.assoc] at hnat
      have he1 := (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁)).hom.naturality
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h₂ E.sheaf).symm)
      simp only [Functor.comp_map, eqToHom_map] at he1
      dsimp only [Functor.comp_obj]
      simp only [pullbackTop_obj_globalIso]
      dsimp only [pullbackTop, Functor.comp_obj, enlarge, pullback]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
        FiniteLocallyFreeSheaf.pullback_map_hom, pullbackComp_app_hom_hom,
        pullbackCompIsoOfCommSq_hom_app_hom, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [reassoc_of% he1]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hmid, reassoc_of% hnat]
      simp only [eqToHom_trans])
    fun f ↦ hom_ext ((FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).hom.naturality f.hom.hom)

private def pullbackTopOfEqId {k : X ⟶ X} (hk : k ≫ σ = σ ≫ k) (h : k = 𝟙 X) :
    pullbackTop k hk ≅ 𝟭 _ := by
  subst k
  exact pullbackTopId σ

/-- The composite pullback along a section and its retraction is the identity. -/
def pullbackTopCompIsoId {Y : Scheme.{u}} {τ : Y ⟶ Y} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : f ≫ τ = σ ≫ f) (hg : g ≫ σ = τ ≫ g) (h : f ≫ g = 𝟙 X) :
    pullbackTop g hg ⋙ pullbackTop f hf ≅ 𝟭 _ :=
  pullbackTopComp f g hf hg ≪≫
    pullbackTopOfEqId ((CommSq.mk hf).horiz_comp (CommSq.mk hg)).w h

/-- Transport of pole-free relative difference connections along an equivariant scheme
isomorphism `e : X' ≅ X`. -/
-- Reduce the source and target sheaves of the unit and counit components.
@[expose]
def equivOfIsoTop {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom) :
    RelativeDifferenceConnection σ (⊤ : X.IdealSheafData) ≌
      RelativeDifferenceConnection σ' (⊤ : X'.IdealSheafData) :=
  let hcomm_inv : e.inv ≫ σ' = σ ≫ e.inv := (CommSq.mk hcomm).horiz_inv.w
  CategoryTheory.Equivalence.mk (pullbackTop e.hom hcomm) (pullbackTop e.inv hcomm_inv)
    (pullbackTopCompIsoId hcomm_inv hcomm e.inv_hom_id).symm
    (pullbackTopCompIsoId hcomm hcomm_inv e.hom_inv_id)

@[simp]
lemma pullbackTopId_hom_app_hom_hom {X : Scheme.{u}} (σ : X ⟶ X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopId σ).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackId X).hom.app E.sheaf := (rfl)

@[simp]
lemma pullbackTopComp_hom_app_hom_hom {X₁ X₂ X₃ : Scheme.{u}}
    {σ₁ : X₁ ⟶ X₁} {σ₂ : X₂ ⟶ X₂} {σ₃ : X₃ ⟶ X₃}
    (h₁ : X₁ ⟶ X₂) (h₂ : X₂ ⟶ X₃) (hc₁ : h₁ ≫ σ₂ = σ₁ ≫ h₁) (hc₂ : h₂ ≫ σ₃ = σ₂ ≫ h₂)
    (E : RelativeDifferenceConnection σ₃ (⊤ : X₃.IdealSheafData)) :
    ((pullbackTopComp h₁ h₂ hc₁ hc₂).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).hom.app E.sheaf := (rfl)

@[simp]
lemma pullbackTopId_inv_app_hom_hom {X : Scheme.{u}} (σ : X ⟶ X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopId σ).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackId X).inv.app E.sheaf := (rfl)

@[simp]
lemma pullbackTopComp_inv_app_hom_hom {X₁ X₂ X₃ : Scheme.{u}}
    {σ₁ : X₁ ⟶ X₁} {σ₂ : X₂ ⟶ X₂} {σ₃ : X₃ ⟶ X₃}
    (h₁ : X₁ ⟶ X₂) (h₂ : X₂ ⟶ X₃) (hc₁ : h₁ ≫ σ₂ = σ₁ ≫ h₁) (hc₂ : h₂ ≫ σ₃ = σ₂ ≫ h₂)
    (E : RelativeDifferenceConnection σ₃ (⊤ : X₃.IdealSheafData)) :
    ((pullbackTopComp h₁ h₂ hc₁ hc₂).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).inv.app E.sheaf := (rfl)

@[simp]
lemma equivOfIsoTop_functor {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom) :
    (equivOfIsoTop e hcomm).functor = pullbackTop e.hom hcomm := (rfl)

@[simp]
lemma equivOfIsoTop_inverse {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom) :
    (equivOfIsoTop e hcomm).inverse = pullbackTop e.inv (by
      rw [← cancel_mono e.hom, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id,
        ← hcomm, e.inv_hom_id_assoc]) := (rfl)


private lemma pullbackTopOfEqId_hom_app {k : X ⟶ X} (hk : k ≫ σ = σ ≫ k) (h : k = 𝟙 X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopOfEqId hk h).hom.app E).hom.hom =
      (eqToHom (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) h)).app E.sheaf ≫
        (pullbackId X).hom.app E.sheaf := by
  subst k
  rw [eqToHom_refl, NatTrans.id_app, Category.id_comp]
  exact pullbackTopId_hom_app_hom_hom σ E

private lemma pullbackTopOfEqId_inv_app {k : X ⟶ X} (hk : k ≫ σ = σ ≫ k) (h : k = 𝟙 X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopOfEqId hk h).inv.app E).hom.hom =
      (pullbackId X).inv.app E.sheaf ≫
        (eqToHom (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) h).symm).app E.sheaf := by
  subst k
  rw [eqToHom_refl, NatTrans.id_app, Category.comp_id]
  exact pullbackTopId_inv_app_hom_hom σ E

@[simp]
lemma pullbackTopCompIsoId_hom_app_hom_hom {Y : Scheme.{u}} {τ : Y ⟶ Y} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : f ≫ τ = σ ≫ f) (hg : g ≫ σ = τ ≫ g) (h : f ≫ g = 𝟙 X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopCompIsoId hf hg h).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId h).hom.app E.sheaf := by
  exact (congrArg₂ (· ≫ ·) (pullbackTopComp_hom_app_hom_hom f g hf hg E)
    (pullbackTopOfEqId_hom_app ((CommSq.mk hf).horiz_comp (CommSq.mk hg)).w h E)).trans
    (pullbackCompIsoId_hom_app h E.sheaf).symm

@[simp]
lemma pullbackTopCompIsoId_inv_app_hom_hom {Y : Scheme.{u}} {τ : Y ⟶ Y} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : f ≫ τ = σ ≫ f) (hg : g ≫ σ = τ ≫ g) (h : f ≫ g = 𝟙 X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopCompIsoId hf hg h).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId h).inv.app E.sheaf := by
  exact (congrArg₂ (· ≫ ·)
    (pullbackTopOfEqId_inv_app ((CommSq.mk hf).horiz_comp (CommSq.mk hg)).w h E)
    (pullbackTopComp_inv_app_hom_hom f g hf hg E)).trans
    (pullbackCompIsoId_inv_app h E.sheaf).symm

@[simp]
lemma equivOfIsoTop_counitIso_hom_app_hom_hom {X' : Scheme.{u}} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom)
    (E : RelativeDifferenceConnection σ' (⊤ : X'.IdealSheafData)) :
    ((equivOfIsoTop e hcomm).counitIso.hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId e.hom_inv_id).hom.app E.sheaf := by
  exact pullbackTopCompIsoId_hom_app_hom_hom hcomm (CommSq.mk hcomm).horiz_inv.w
    e.hom_inv_id E

private lemma adjointifyη_hom_app {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {G : B ⥤ A} (η : 𝟭 A ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 B) (a : A) :
    (CategoryTheory.Equivalence.adjointifyη η ε).hom.app a =
      η.hom.app a ≫ G.map (ε.inv.app (F.obj a)) ≫ G.map (F.map (η.inv.app a)) := by
  dsimp [CategoryTheory.Equivalence.adjointifyη, Trans.trans]
  simp only [Category.comp_id, Category.assoc]

/-- The unit includes the adjointification used by `Equivalence.mk`. -/
@[simp]
lemma equivOfIsoTop_unitIso_hom_app_hom_hom {X' : Scheme.{u}} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((equivOfIsoTop e hcomm).unitIso.hom.app E).hom.hom =
      (CategoryTheory.Equivalence.adjointifyη
        (FiniteLocallyFreeSheaf.pullbackCompIsoId e.inv_hom_id).symm
        (FiniteLocallyFreeSheaf.pullbackCompIsoId e.hom_inv_id)).hom.app E.sheaf := by
  dsimp only [equivOfIsoTop, CategoryTheory.Equivalence.mk]
  rw [adjointifyη_hom_app, adjointifyη_hom_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, pullbackTop_map_hom,
    Iso.symm_hom, Iso.symm_inv, pullbackTopCompIsoId_hom_app_hom_hom,
    pullbackTopCompIsoId_inv_app_hom_hom]
  rfl

end Top

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

end
