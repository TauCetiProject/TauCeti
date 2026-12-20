/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.TopComplement
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Functoriality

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

private def topComplPullbackFullyFaithful (X : Scheme.{u}) :
    Functor.FullyFaithful
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)) :=
  (FiniteLocallyFreeSheaf.pullbackEquivOfIso
    (asIso (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl))).fullyFaithfulFunctor

/-- The global connection isomorphism `E ≅ σ^* E` of a pole-free relative difference connection. -/
def globalIso (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    E.sheaf ≅ (FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf :=
  (topComplPullbackFullyFaithful X).isoEquiv.symm E.iso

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
  dsimp only [globalIso, ofGlobalIso]
  rw [mk_iso]
  exact (topComplPullbackFullyFaithful X).isoEquiv.symm_apply_apply A

lemma iso_eq_mapIso_globalIso (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    E.iso = (FiniteLocallyFreeSheaf.pullback
      (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)).mapIso E.globalIso :=
  ((topComplPullbackFullyFaithful X).isoEquiv.apply_symm_apply E.iso).symm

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
  rw [E.iso_eq_mapIso_globalIso, F.iso_eq_mapIso_globalIso, Functor.mapIso_hom,
    Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  let j := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)
  exact (j.map_injective.eq_iff).symm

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
abbrev isoMkOfGlobalIso {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (e : E.sheaf ≅ F.sheaf)
    (h : E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map e.hom =
      e.hom ≫ F.globalIso.hom) :
    E ≅ F :=
  isoMk e ((comm_globalIso_iff e.hom).mp h)

/-- Recover a pole-free connection from its global connection isomorphism. -/
def ofGlobalIsoGlobalIso (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ofGlobalIso E.sheaf E.globalIso ≅ E :=
  isoMkOfGlobalIso (Iso.refl _) (by
    rw [globalIso_ofGlobalIso, Iso.refl_hom, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp])

@[simp] lemma ofGlobalIsoGlobalIso_hom_hom_hom
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    (ofGlobalIsoGlobalIso E).hom.hom.hom = 𝟙 E.sheaf := isoMk_hom_hom_hom _ _

@[simp] lemma ofGlobalIsoGlobalIso_inv_hom_hom
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    (ofGlobalIsoGlobalIso E).inv.hom.hom = 𝟙 E.sheaf := isoMk_inv_hom_hom _ _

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
  rw [pullback_obj_iso, pullbackIso_hom, E.iso_eq_mapIso_globalIso, Functor.mapIso_hom,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    pullbackCompIsoOfCommSq_inv_eq_flip]
  refine Eq.trans ?_ ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι
    (I.comap h).support.compl)).map_comp _ _).symm
  have hnat := NatIso.naturality_2_assoc c E.globalIso.hom
    ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)).map
      ((pullbackCompIsoOfCommSq (CommSq.mk hc)).hom.app E.sheaf))
  dsimp only [c, I, Functor.comp_map] at hnat
  exact hnat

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
  have : j.Faithful := (topComplPullbackFullyFaithful X').faithful
  have hn := NatIso.naturality_2 c ((FiniteLocallyFreeSheaf.pullback h).mapIso E.globalIso ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (CommSq.mk hcomm)).app E.sheaf).hom
  dsimp only [Functor.comp_map] at hn
  apply Iso.ext
  apply j.map_injective
  rw [← Functor.mapIso_hom]
  unfold j
  rw [← iso_eq_mapIso_globalIso]
  dsimp only [pullbackTop, Functor.comp_obj]
  rw [enlarge_obj_iso, enlargeIso_hom, pullback_top_iso_hom]
  -- The restricted maps have the same source by enlarge_obj_sheaf and pullback_obj_sheaf.
  exact hn

/-- The forward global connection isomorphism after pullback, on underlying modules. -/
lemma pullbackTop_obj_globalIso_hom_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hc : h ≫ σ = σ' ≫ h)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTop h hc).obj E).globalIso.hom.hom =
      eqToHom (by simp only [pullbackTop_obj_sheaf, pullback_obj_obj]) ≫
        (Scheme.Modules.pullback h).map
          (E.globalIso.hom.hom ≫ eqToHom (pullback_obj_obj σ E.sheaf)) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc)).hom.app E.sheaf.obj ≫
        eqToHom (by simp only [Functor.comp_obj, pullbackTop_obj_sheaf, pullback_obj_obj]) := by
  rw [pullbackTop_obj_globalIso]
  dsimp only [pullbackTop, Functor.comp_obj, enlarge, pullback]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    pullbackCompIsoOfCommSq_hom_app_hom,
    Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]

/-- The inverse global connection isomorphism after pullback, on underlying modules. -/
lemma pullbackTop_obj_globalIso_inv_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hc : h ≫ σ = σ' ≫ h)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTop h hc).obj E).globalIso.inv.hom =
      eqToHom (by simp only [Functor.comp_obj, pullbackTop_obj_sheaf, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc)).inv.app E.sheaf.obj ≫
        (Scheme.Modules.pullback h).map
          (eqToHom (pullback_obj_obj σ E.sheaf).symm ≫ E.globalIso.inv.hom) ≫
        eqToHom (by simp only [pullbackTop_obj_sheaf, pullback_obj_obj]) := by
  rw [pullbackTop_obj_globalIso]
  dsimp only [pullbackTop, Functor.comp_obj, enlarge, pullback]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    pullbackCompIsoOfCommSq_inv_app_hom,
    Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]

@[simp]
lemma pullbackTop_map_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (f : E ⟶ F) :
    ((pullbackTop h hcomm).map f).hom.hom = (FiniteLocallyFreeSheaf.pullback h).map f.hom.hom :=
  (rfl)

private lemma pullbackCompIsoOfCommSq_horiz_comp_with_pullbackComp {X₁ X₂ X₃ : Scheme.{u}}
    {σ₁ : X₁ ⟶ X₁} {σ₂ : X₂ ⟶ X₂} {σ₃ : X₃ ⟶ X₃}
    (h₁ : X₁ ⟶ X₂) (h₂ : X₂ ⟶ X₃) (hc₁ : h₁ ≫ σ₂ = σ₁ ≫ h₁) (hc₂ : h₂ ≫ σ₃ = σ₂ ≫ h₂)
    (M : X₃.Modules) :
    (Scheme.Modules.pullback h₁).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₂)).hom.app M) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁)).hom.app
        ((Scheme.Modules.pullback h₂).obj M) ≫
      (Scheme.Modules.pullback σ₁).map ((Scheme.Modules.pullbackComp h₁ h₂).hom.app
        M) =
    (Scheme.Modules.pullbackComp h₁ h₂).hom.app
        ((Scheme.Modules.pullback σ₃).obj M) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq
        ((CommSq.mk hc₁).horiz_comp (CommSq.mk hc₂))).hom.app M := by
  rw [← cancel_epi ((Scheme.Modules.pullbackComp h₁ h₂).inv.app _),
    Iso.inv_hom_id_app_assoc,
    ← Scheme.Modules.pullbackCompIsoOfCommSq_horiz_comp_hom_app_assoc
      (CommSq.mk hc₁) (CommSq.mk hc₂) M,
    ← (Scheme.Modules.pullback σ₁).map_comp, Iso.inv_hom_id_app,
    (Scheme.Modules.pullback σ₁).map_id, Category.comp_id]

/-- Pulling back a pole-free connection along a composite of equivariant morphisms agrees with
successive pullback. -/
def pullbackTopComp {X₁ X₂ X₃ : Scheme.{u}} {σ₁ : X₁ ⟶ X₁} {σ₂ : X₂ ⟶ X₂} {σ₃ : X₃ ⟶ X₃}
    (h₁ : X₁ ⟶ X₂) (h₂ : X₂ ⟶ X₃) (hc₁ : h₁ ≫ σ₂ = σ₁ ≫ h₁) (hc₂ : h₂ ≫ σ₃ = σ₂ ≫ h₂) :
    pullbackTop h₂ hc₂ ⋙ pullbackTop h₁ hc₁ ≅
      pullbackTop (h₁ ≫ h₂) ((CommSq.mk hc₁).horiz_comp (CommSq.mk hc₂)).w :=
  NatIso.ofComponents
    (fun E ↦ isoMkOfGlobalIso ((FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).app E.sheaf) <| by
      apply ObjectProperty.hom_ext
      have hnat := (Scheme.Modules.pullbackComp h₁ h₂).hom.naturality
        (E.globalIso.hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ₃ E.sheaf))
      simp only [Functor.comp_map, Functor.map_comp, eqToHom_map, Category.assoc] at hnat
      have he1 := (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁)).hom.naturality
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h₂ E.sheaf).symm)
      simp only [Functor.comp_map, eqToHom_map] at he1
      dsimp only [Functor.comp_obj]
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        FiniteLocallyFreeSheaf.pullback_map_hom, pullbackTop_obj_globalIso_hom_hom,
        pullbackTop_obj_globalIso_hom_hom, pullbackTop_obj_globalIso_hom_hom]
      simp only [Iso.app_hom, pullbackComp_app_hom_hom, Functor.map_comp, eqToHom_map,
        Category.assoc, eqToHom_trans_assoc]
      -- The component of pullbackComp uses the composite bundle as its source. Normalize
      -- both sheaf projections before mapping its underlying morphism.
      dsimp only [pullbackTop, Functor.comp_obj, enlarge, pullback]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc]
      rw [reassoc_of% he1]
      -- The transports still carry the original pullbackTop objects in their proofs.
      -- Cancel them at the underlying module endpoints on each side.
      conv_rhs =>
        arg 2
        arg 2
        erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hcoh := pullbackCompIsoOfCommSq_horiz_comp_with_pullbackComp h₁ h₂ hc₁ hc₂ E.sheaf.obj
      rw [reassoc_of% hcoh, reassoc_of% hnat]
      erw [eqToHom_trans])
    fun f ↦ comp_isoMk_hom _ _ _ _ _ _
      ((FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).hom.naturality f.hom.hom)

/-- Pulling a pole-free connection back along the identity agrees with the identity functor. -/
def pullbackTopId (σ : X ⟶ X) (hk : 𝟙 X ≫ σ = σ ≫ 𝟙 X) :
    pullbackTop (𝟙 X) hk ≅ 𝟭 _ :=
  pullbackId σ ⊤ hk

@[simp]
lemma pullbackTopId_hom_app_hom_hom (σ : X ⟶ X) (hk : 𝟙 X ≫ σ = σ ≫ 𝟙 X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopId σ hk).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackId X).hom.app E.sheaf :=
  (pullbackId_hom_app_hom_hom σ ⊤ hk E).trans (Category.id_comp _)

@[simp]
lemma pullbackTopId_inv_app_hom_hom (σ : X ⟶ X) (hk : 𝟙 X ≫ σ = σ ≫ 𝟙 X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopId σ hk).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackId X).inv.app E.sheaf :=
  (pullbackId_inv_app_hom_hom σ ⊤ hk E).trans (Category.comp_id _)

private def pullbackTopOfEqId {k : X ⟶ X} (hk : k ≫ σ = σ ≫ k) (h : k = 𝟙 X) :
    pullbackTop k hk ≅ 𝟭 _ := by
  subst k
  exact pullbackTopId σ hk

/-- The composite pullback along a section and its retraction is the identity. -/
def pullbackTopCompIsoId {Y : Scheme.{u}} {τ : Y ⟶ Y} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : f ≫ τ = σ ≫ f) (hg : g ≫ σ = τ ≫ g) (h : f ≫ g = 𝟙 X) :
    pullbackTop g hg ⋙ pullbackTop f hf ≅ 𝟭 _ :=
  pullbackTopComp f g hf hg ≪≫
    pullbackTopOfEqId ((CommSq.mk hf).horiz_comp (CommSq.mk hg)).w h

@[simp]
lemma pullbackTopComp_hom_app_hom_hom {X₁ X₂ X₃ : Scheme.{u}}
    {σ₁ : X₁ ⟶ X₁} {σ₂ : X₂ ⟶ X₂} {σ₃ : X₃ ⟶ X₃}
    (h₁ : X₁ ⟶ X₂) (h₂ : X₂ ⟶ X₃) (hc₁ : h₁ ≫ σ₂ = σ₁ ≫ h₁) (hc₂ : h₂ ≫ σ₃ = σ₂ ≫ h₂)
    (E : RelativeDifferenceConnection σ₃ (⊤ : X₃.IdealSheafData)) :
    ((pullbackTopComp h₁ h₂ hc₁ hc₂).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).hom.app E.sheaf := by
    dsimp only [pullbackTopComp, NatIso.ofComponents_hom_app]
    exact isoMk_hom_hom_hom _ _

@[simp]
lemma pullbackTopComp_inv_app_hom_hom {X₁ X₂ X₃ : Scheme.{u}}
    {σ₁ : X₁ ⟶ X₁} {σ₂ : X₂ ⟶ X₂} {σ₃ : X₃ ⟶ X₃}
    (h₁ : X₁ ⟶ X₂) (h₂ : X₂ ⟶ X₃) (hc₁ : h₁ ≫ σ₂ = σ₁ ≫ h₁) (hc₂ : h₂ ≫ σ₃ = σ₂ ≫ h₂)
    (E : RelativeDifferenceConnection σ₃ (⊤ : X₃.IdealSheafData)) :
    ((pullbackTopComp h₁ h₂ hc₁ hc₂).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).inv.app E.sheaf := by
    dsimp only [pullbackTopComp, NatIso.ofComponents_inv_app]
    exact isoMk_inv_hom_hom _ _

private lemma pullbackTopOfEqId_hom_app {k : X ⟶ X} (hk : k ≫ σ = σ ≫ k) (h : k = 𝟙 X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopOfEqId hk h).hom.app E).hom.hom =
      (eqToHom (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) h)).app E.sheaf ≫
        (FiniteLocallyFreeSheaf.pullbackId X).hom.app E.sheaf := by
  subst k
  rw [eqToHom_refl, NatTrans.id_app, Category.id_comp]
  dsimp only [pullbackTopOfEqId]
  exact pullbackTopId_hom_app_hom_hom σ hk E

private lemma pullbackTopOfEqId_inv_app {k : X ⟶ X} (hk : k ≫ σ = σ ≫ k) (h : k = 𝟙 X)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTopOfEqId hk h).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackId X).inv.app E.sheaf ≫
        (eqToHom (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) h).symm).app E.sheaf := by
  subst k
  rw [eqToHom_refl, NatTrans.id_app, Category.comp_id]
  dsimp only [pullbackTopOfEqId]
  exact pullbackTopId_inv_app_hom_hom σ hk E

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

/-- Transport of pole-free relative difference connections along an equivariant scheme
isomorphism `e : X' ≅ X`. -/
-- Reduce the source and target sheaves of the unit and counit components.
@[expose]
def equivOfIsoTop {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom) :
    RelativeDifferenceConnection σ (⊤ : X.IdealSheafData) ≌
      RelativeDifferenceConnection σ' (⊤ : X'.IdealSheafData) := by
  let hcomm_inv : e.inv ≫ σ' = σ ≫ e.inv := (CommSq.mk hcomm).horiz_inv.w
  refine CategoryTheory.Equivalence.mk' (pullbackTop e.hom hcomm) (pullbackTop e.inv hcomm_inv)
    (pullbackTopCompIsoId hcomm_inv hcomm e.inv_hom_id).symm
    (pullbackTopCompIsoId hcomm hcomm_inv e.hom_inv_id) ?_
  intro E
  apply hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    ObjectProperty.FullSubcategory.id_hom, Inserter.id_hom, pullbackTop_map_hom, Iso.symm_hom,
    pullbackTopCompIsoId_inv_app_hom_hom, pullbackTopCompIsoId_hom_app_hom_hom]
  exact (FiniteLocallyFreeSheaf.pullbackEquivOfIso e).functor_unitIso_comp E.sheaf

@[simp]
lemma equivOfIsoTop_functor {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom) :
    (equivOfIsoTop e hcomm).functor = pullbackTop e.hom hcomm := (rfl)

@[simp]
lemma equivOfIsoTop_inverse {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom) :
    (equivOfIsoTop e hcomm).inverse = pullbackTop e.inv (CommSq.mk hcomm).horiz_inv.w := (rfl)

@[simp]
lemma equivOfIsoTop_counitIso_hom_app_hom_hom {X' : Scheme.{u}} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom)
    (E : RelativeDifferenceConnection σ' (⊤ : X'.IdealSheafData)) :
    ((equivOfIsoTop e hcomm).counitIso.hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId e.hom_inv_id).hom.app E.sheaf := by
  exact pullbackTopCompIsoId_hom_app_hom_hom hcomm (CommSq.mk hcomm).horiz_inv.w
    e.hom_inv_id E

@[simp]
lemma equivOfIsoTop_unitIso_hom_app_hom_hom {X' : Scheme.{u}} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((equivOfIsoTop e hcomm).unitIso.hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId e.inv_hom_id).inv.app E.sheaf :=
  pullbackTopCompIsoId_inv_app_hom_hom (CommSq.mk hcomm).horiz_inv.w hcomm e.inv_hom_id E

@[simp]
lemma equivOfIsoTop_counitIso_inv_app_hom_hom {X' : Scheme.{u}} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom)
    (E : RelativeDifferenceConnection σ' (⊤ : X'.IdealSheafData)) :
    ((equivOfIsoTop e hcomm).counitIso.inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId e.hom_inv_id).inv.app E.sheaf := by
  exact pullbackTopCompIsoId_inv_app_hom_hom hcomm (CommSq.mk hcomm).horiz_inv.w
    e.hom_inv_id E

@[simp]
lemma equivOfIsoTop_unitIso_inv_app_hom_hom {X' : Scheme.{u}} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom)
    (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((equivOfIsoTop e hcomm).unitIso.inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId e.inv_hom_id).hom.app E.sheaf :=
  pullbackTopCompIsoId_hom_app_hom_hom (CommSq.mk hcomm).horiz_inv.w hcomm e.inv_hom_id E

end Top

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

end
