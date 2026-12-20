/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Affine equivalence for pole-free relative difference connections

A pole-free relative difference connection (`I = ⊤`) on a scheme `(X, σ)` consists of a finite
locally free `𝒪_X`-module `E` together with a global isomorphism `A : E ≅ σ^* E`. We extract
and reconstruct this global isomorphism (`globalIso`, `ofGlobalIso`), construct pole-free
equivariant pullback (`pullbackTop`) with its identity and composition comparisons, and deduce
transport along equivariant scheme isomorphisms (`equivOfIso`).

Over an affine scheme `Spec R` with `σ : R ⟶ R`, we construct the equivalence
`affineEquivalence σ` between pole-free relative difference connections on `(Spec R, Spec σ)` and
finite projective linearized Frobenius modules over `(R, σ)`, sending `A` to the inverse of the
linearization `L`, together with its base-change compatibility along any intertwining ring map
`f : R ⟶ S` (`affineEquivalencePullbackIso`).

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 and Corollary II.5.5.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped ChangeOfRings

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf

universe u

noncomputable section

section Top

variable {X : Scheme.{u}} {σ : X ⟶ X}

/-- The canonical isomorphism identifying the complement of the empty closed subscheme `V(⊤)`
with `X`. -/
def topComplIso (X : Scheme.{u}) :
    ((⊤ : X.IdealSheafData).support.compl : Scheme.{u}) ≅ X :=
  X.isoOfEq (by ext x; simp [Scheme.IdealSheafData.support_top]) ≪≫ X.topIso

@[simp]
lemma topComplIso_hom (X : Scheme.{u}) :
    (topComplIso X).hom = Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl := by
  rw [topComplIso, Iso.trans_hom, Scheme.topIso_hom, Scheme.isoOfEq_hom_ι]

/-- Restricting a finite locally free sheaf to `X ∖ V(⊤)` and pulling back along
`(topComplIso X).inv` is naturally isomorphic to the identity functor. -/
def pullbackTopComplCompInv (X : Scheme.{u}) :
    FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) ⋙
        FiniteLocallyFreeSheaf.pullback (topComplIso X).inv ≅
      𝟭 (FiniteLocallyFreeSheaf X) :=
  FiniteLocallyFreeSheaf.pullbackComp (topComplIso X).inv
      (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) ≪≫
    eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
      (by rw [← topComplIso_hom, (topComplIso X).inv_hom_id])) ≪≫
    FiniteLocallyFreeSheaf.pullbackId X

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
  have h := (pullbackTopComplCompInv X).hom.naturality A.hom
  dsimp only [Functor.comp_map, Functor.id_map] at h
  simp only [globalIso, ofGlobalIso, mk_iso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  exact (congrArg ((pullbackTopComplCompInv X).inv.app E ≫ ·) h).trans
    (Iso.inv_hom_id_app_assoc (pullbackTopComplCompInv X) E A.hom)

/-- A sheaf map between pole-free connections is horizontal iff it intertwines their global
connection isomorphisms. -/
lemma comm_globalIso_iff {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (f : E.sheaf ⟶ F.sheaf) :
    E.iso.hom ≫ (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ).map f) =
      (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)).map f ≫ F.iso.hom ↔
    E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map f = f ≫ F.globalIso.hom := by
  let j := FiniteLocallyFreeSheaf.pullback (topComplIso X).inv
  let η := pullbackTopComplCompInv X
  have h1 := η.inv.naturality f
  have h2 := η.hom.naturality ((FiniteLocallyFreeSheaf.pullback σ).map f)
  dsimp only [j, η, Functor.comp_map, Functor.id_map] at h1 h2
  have hL : E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map f =
      η.inv.app E.sheaf ≫ j.map (E.iso.hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map ((FiniteLocallyFreeSheaf.pullback σ).map f)) ≫
        η.hom.app _ := by
    simp only [globalIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.map_comp, Category.assoc, j, η]
    rw [← h2]
  have hR : f ≫ F.globalIso.hom =
      η.inv.app E.sheaf ≫ j.map ((FiniteLocallyFreeSheaf.pullback _).map f ≫ F.iso.hom) ≫
        η.hom.app _ := by
    simp only [globalIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.map_comp, Category.assoc, j, η]
    rw [reassoc_of% h1]
  rw [hL, hR]
  have e : j ⋙ FiniteLocallyFreeSheaf.pullback
      (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) ≅ 𝟭 _ :=
    FiniteLocallyFreeSheaf.pullbackComp (Scheme.Opens.ι _) (topComplIso X).inv ≪≫
      eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
        (by rw [← topComplIso_hom, (topComplIso X).hom_inv_id])) ≪≫
      FiniteLocallyFreeSheaf.pullbackId _
  have : j.Faithful := Functor.Faithful.of_comp_iso e
  exact ⟨fun hf ↦ by rw [hf], fun hf ↦ j.map_injective <|
    (cancel_epi (η.inv.app E.sheaf)).mp ((cancel_mono (η.hom.app _)).mp hf)⟩

/-- The underlying morphism of a horizontal map between pole-free connections intertwines their
global connection isomorphisms. -/
@[reassoc (attr := simp)]
lemma comm_globalIso {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)} (f : E ⟶ F) :
    E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map f.hom.hom =
      f.hom.hom ≫ F.globalIso.hom :=
  (comm_globalIso_iff f.hom.hom).mp (comm f)

/-- Construct a horizontal morphism between pole-free connections from a sheaf map intertwining
their global connection isomorphisms. -/
abbrev homMkOfGlobalIso {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (f : E.sheaf ⟶ F.sheaf)
    (h : E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map f = f ≫ F.globalIso.hom) :
    E ⟶ F :=
  homMk f ((comm_globalIso_iff f).mpr h)

/-- Construct an isomorphism between pole-free connections from a sheaf isomorphism whose forward
map intertwines their global connection isomorphisms. -/
def isoMkOfGlobalIso {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (e : E.sheaf ≅ F.sheaf)
    (h : E.globalIso.hom ≫ (FiniteLocallyFreeSheaf.pullback σ).map e.hom =
      e.hom ≫ F.globalIso.hom) :
    E ≅ F where
  hom := homMkOfGlobalIso e.hom h
  inv := homMkOfGlobalIso e.inv <| by
    apply (cancel_epi e.hom).mp
    apply (cancel_mono ((FiniteLocallyFreeSheaf.pullback σ).map e.hom)).mp
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id, e.hom_inv_id_assoc, h]
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
lemma isoMkOfGlobalIso_hom_hom_hom {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (e : E.sheaf ≅ F.sheaf) (h) :
    (isoMkOfGlobalIso e h).hom.hom.hom = e.hom := (rfl)

@[simp]
lemma isoMkOfGlobalIso_inv_hom_hom {E F : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)}
    (e : E.sheaf ≅ F.sheaf) (h) :
    (isoMkOfGlobalIso e h).inv.hom.hom = e.inv := (rfl)

-- Exposed so object projections reduce in dependent globalIso and map statements below.
/-- Pullback of pole-free relative difference connections along an equivariant morphism
`h : X' ⟶ X` with `h ≫ σ = σ' ≫ h`. -/
@[expose]
def pullbackTop {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) :
    RelativeDifferenceConnection σ (⊤ : X.IdealSheafData) ⥤
      RelativeDifferenceConnection σ' (⊤ : X'.IdealSheafData) where
  obj E := ofGlobalIso ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf)
    ((FiniteLocallyFreeSheaf.pullback h).mapIso E.globalIso ≪≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (CommSq.mk hcomm)).app E.sheaf)
  map {E F} f := homMkOfGlobalIso ((FiniteLocallyFreeSheaf.pullback h).map f.hom.hom) <| by
    simp only [globalIso_ofGlobalIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Category.assoc]
    have hnat := (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
      (CommSq.mk hcomm)).hom.naturality f.hom.hom
    dsimp only [Functor.comp_map] at hnat
    rw [← hnat, ← Category.assoc, ← Functor.map_comp, comm_globalIso f, Functor.map_comp,
      Category.assoc]
  map_id _ := hom_ext ((FiniteLocallyFreeSheaf.pullback h).map_id _)
  map_comp _ _ := hom_ext ((FiniteLocallyFreeSheaf.pullback h).map_comp _ _)

@[simp]
lemma pullbackTop_obj_sheaf {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTop h hcomm).obj E).sheaf = (FiniteLocallyFreeSheaf.pullback h).obj E.sheaf := (rfl)

@[simp]
lemma pullbackTop_obj_globalIso {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (E : RelativeDifferenceConnection σ (⊤ : X.IdealSheafData)) :
    ((pullbackTop h hcomm).obj E).globalIso =
      (FiniteLocallyFreeSheaf.pullback h).mapIso E.globalIso ≪≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (CommSq.mk hcomm)).app E.sheaf :=
  globalIso_ofGlobalIso _ _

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
      have hmid :
          (Scheme.Modules.pullbackCompIsoOfCommSq
            (CommSq.mk (by simp : 𝟙 X ≫ σ = σ ≫ 𝟙 X))).hom.app E.sheaf.obj ≫
            (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackId X).hom.app E.sheaf.obj) =
          (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback σ).obj E.sheaf.obj) := by
        rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
        apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 X) σ).inv.app E.sheaf.obj)).mp
        have h1 := Scheme.Modules.pseudofunctor_right_unitality_app σ E.sheaf.obj
        have h2 := Scheme.Modules.pullbackComp_id_hom σ E.sheaf.obj
        simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, Category.assoc,
          Iso.inv_hom_id_app_assoc, h1, ← h2]
        simp
      dsimp only [pullbackTop, Functor.id_obj]
      simp only [globalIso_ofGlobalIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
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
      pullbackTop (h₁ ≫ h₂) (by rw [Category.assoc, hc₂, ← Category.assoc, hc₁, Category.assoc]) :=
  NatIso.ofComponents
    (fun E ↦ isoMkOfGlobalIso ((FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).app E.sheaf) <| by
      apply ObjectProperty.hom_ext
      have hh := Scheme.Modules.pullbackCompIsoOfCommSq_horiz_comp_hom_app
        (CommSq.mk hc₁) (CommSq.mk hc₂) E.sheaf.obj
      have hmid :
          (Scheme.Modules.pullback h₁).map
              ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₂)).hom.app E.sheaf.obj) ≫
            (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁)).hom.app
              ((Scheme.Modules.pullback h₂).obj E.sheaf.obj) ≫
            (Scheme.Modules.pullback σ₁).map
              ((Scheme.Modules.pullbackComp h₁ h₂).hom.app E.sheaf.obj) =
          (Scheme.Modules.pullbackComp h₁ h₂).hom.app
              ((Scheme.Modules.pullback σ₃).obj E.sheaf.obj) ≫
            (Scheme.Modules.pullbackCompIsoOfCommSq
              (CommSq.mk (by
                rw [Category.assoc, hc₂, ← Category.assoc, hc₁, Category.assoc]))).hom.app
                E.sheaf.obj := by
        apply (cancel_epi ((Scheme.Modules.pullbackComp h₁ h₂).inv.app
          ((Scheme.Modules.pullback σ₃).obj E.sheaf.obj))).mp
        rw [Iso.inv_hom_id_app_assoc, ← reassoc_of% hh, ← (Scheme.Modules.pullback σ₁).map_comp,
          Iso.inv_hom_id_app, (Scheme.Modules.pullback σ₁).map_id, Category.comp_id]
      have hnat := (Scheme.Modules.pullbackComp h₁ h₂).hom.naturality
        (E.globalIso.hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ₃ E.sheaf))
      simp only [Functor.comp_map, Functor.map_comp, eqToHom_map, Category.assoc] at hnat
      have he1 := (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁)).hom.naturality
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h₂ E.sheaf).symm)
      simp only [Functor.comp_map, eqToHom_map] at he1
      dsimp only [Functor.comp_obj, pullbackTop]
      simp only [globalIso_ofGlobalIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
        FiniteLocallyFreeSheaf.pullback_map_hom, pullbackComp_app_hom_hom,
        pullbackCompIsoOfCommSq_hom_app_hom, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [reassoc_of% he1]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hmid, reassoc_of% hnat]
      simp only [eqToHom_trans])
    fun f ↦ hom_ext ((FiniteLocallyFreeSheaf.pullbackComp h₁ h₂).hom.naturality f.hom.hom)

/-- Transport of pole-free relative difference connections along an equivariant scheme
isomorphism `e : X' ≅ X`. -/
def equivOfIso {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (e : X' ≅ X)
    (hcomm : e.hom ≫ σ = σ' ≫ e.hom) :
    RelativeDifferenceConnection σ (⊤ : X.IdealSheafData) ≌
      RelativeDifferenceConnection σ' (⊤ : X'.IdealSheafData) :=
  let hcomm_inv : e.inv ≫ σ' = σ ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id,
      ← hcomm, e.inv_hom_id_assoc]
  CategoryTheory.Equivalence.mk (pullbackTop e.hom hcomm) (pullbackTop e.inv hcomm_inv)
    ((pullbackTopId σ).symm ≪≫
      eqToIso (by congr 1; exact e.inv_hom_id.symm) ≪≫
      (pullbackTopComp e.inv e.hom hcomm_inv hcomm).symm)
    (pullbackTopComp e.hom e.inv hcomm hcomm_inv ≪≫
      eqToIso (by congr 1; exact e.hom_inv_id) ≪≫
      pullbackTopId σ')

end Top

section Affine

variable {R : CommRingCat.{u}} (σ : R ⟶ R)

/-- `tilde.toTildeΓNatIso` intertwines `extendScalars σ` with `tildeFunctorCompPullbackIso σ` and
`moduleSpecΓPullback σ`. -/
private lemma extendScalars_toTildeΓ_comp_moduleSpecΓPullback (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars σ.hom).map ((tilde.toTildeΓNatIso (R := R)).hom.app M) ≫
        σ.moduleSpecΓPullback.app ((tilde.functor R).obj M) =
      (tilde.toTildeΓNatIso (R := R)).hom.app ((ModuleCat.extendScalars σ.hom).obj M) ≫
        moduleSpecΓFunctor.map ((tildeFunctorCompPullbackIso σ).inv.app M) := by
  rw [CommRingCat.Hom.moduleSpecΓPullback_app]
  have hn1 := (tilde.toTildeΓNatIso (R := R)).hom.naturality
    ((ModuleCat.extendScalars σ.hom).map ((tilde.toTildeΓNatIso (R := R)).hom.app M))
  have hn2 := (tildeFunctorCompPullbackIso σ).inv.naturality
    ((tilde.toTildeΓNatIso (R := R)).hom.app M)
  have hlt := (tilde.adjunction (R := R)).left_triangle_components M
  dsimp only [Functor.id_map, Functor.comp_map, Functor.comp_obj] at hn1 hn2 hlt
  rw [reassoc_of% hn1, ← Functor.map_comp_assoc, hn2, Functor.map_comp_assoc,
    ← Functor.map_comp, ← (Scheme.Modules.pullback (Spec.map σ)).map_comp,
    show (tilde.functor R).map (tilde.toTildeΓNatIso.hom.app M) ≫
        tilde.adjunction.counit.app ((tilde.functor R).obj M) =
      (tilde.functor R).map (tilde.adjunction.unit.app M) ≫
        tilde.adjunction.counit.app ((tilde.functor R).obj M) from rfl,
    hlt]
  exact congrArg (fun k ↦ tilde.toTildeΓNatIso.hom.app ((ModuleCat.extendScalars σ.hom).obj M) ≫
      moduleSpecΓFunctor.map ((tildeFunctorCompPullbackIso σ).inv.app M) ≫
      moduleSpecΓFunctor.map k)
    ((Scheme.Modules.pullback (Spec.map σ)).map_id ((tilde.functor R).obj M)) |>.trans (by
      exact (congrArg
        (fun k ↦ tilde.toTildeΓNatIso.hom.app ((ModuleCat.extendScalars σ.hom).obj M) ≫
          moduleSpecΓFunctor.map ((tildeFunctorCompPullbackIso σ).inv.app M) ≫ k)
        (moduleSpecΓFunctor.map_id ((Scheme.Modules.pullback (Spec.map σ)).obj
          ((tilde.functor R).obj M)))).trans
        (congrArg (tilde.toTildeΓNatIso.hom.app ((ModuleCat.extendScalars σ.hom).obj M) ≫ ·)
          (Category.comp_id _)))

-- Exposed so carrier and morphism projections reduce in the statements below.
/-- The forward functor from pole-free relative difference connections on `(Spec R, Spec σ)` to
finite projective linearized Frobenius modules over `(R, σ)`, taking global sections and setting
the linearization to `moduleSpecΓPullbackIso σ ≪≫ Γ(A⁻¹)`. -/
@[expose]
def affineToFrobeniusModule :
    RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData) ⥤
      (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory where
  obj E :=
    ⟨{ carrier := moduleSpecΓFunctor.obj E.sheaf.obj
       linearization :=
         σ.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
           moduleSpecΓFunctor.mapIso
             (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≪≫
               (Scheme.Modules.isFiniteLocallyFree (Spec R)).ι.mapIso E.globalIso.symm) },
      FrobeniusModuleCat.isFiniteProjective_iff.mpr
        (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E.sheaf)⟩
  map {E F} f := ObjectProperty.homMk <| FrobeniusModuleCat.homMk
    (moduleSpecΓFunctor.map f.hom.hom.hom) <| by
      have hnat := σ.moduleSpecΓPullback.naturality f.hom.hom.hom
      dsimp only [Functor.comp_map, Iso.trans_hom, CommRingCat.Hom.moduleSpecΓPullbackIso_hom,
        Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map] at hnat ⊢
      have hgi : E.globalIso.inv.hom ≫ f.hom.hom.hom =
          ((FiniteLocallyFreeSheaf.pullback (Spec.map σ)).map f.hom.hom).hom ≫
            F.globalIso.inv.hom := by
        have h : E.globalIso.inv ≫ f.hom.hom =
            (FiniteLocallyFreeSheaf.pullback (Spec.map σ)).map f.hom.hom ≫ F.globalIso.inv := by
          rw [← cancel_epi E.globalIso.hom, ← cancel_mono F.globalIso.hom]
          simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
            Category.comp_id] using (comm_globalIso f).symm
        exact congrArg
          (fun k : (FiniteLocallyFreeSheaf.pullback (Spec.map σ)).obj E.sheaf ⟶ F.sheaf ↦ k.hom) h
      simp only [CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
      rw [reassoc_of% hnat, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [Category.assoc, hgi, ← Category.assoc]
      simp [FiniteLocallyFreeSheaf.pullback_map_hom, eqToHom_map]
  map_id _ := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <|
    (FrobeniusModuleCat.homMk_hom_f _ _).trans (moduleSpecΓFunctor.map_id _)
  map_comp f g := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <|
    (FrobeniusModuleCat.homMk_hom_f _ _).trans <|
      (moduleSpecΓFunctor.map_comp f.hom.hom.hom g.hom.hom.hom).trans (by
        rw [ObjectProperty.FullSubcategory.comp_hom, FrobeniusModuleCat.comp_hom_f,
          ObjectProperty.homMk_hom, ObjectProperty.homMk_hom,
          FrobeniusModuleCat.homMk_hom_f, FrobeniusModuleCat.homMk_hom_f])

private lemma moduleSpecΓPullbackIso_hom_one_tmul {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (M : (Spec A).Modules) [M.IsQuasicoherent] (m : moduleSpecΓFunctor.obj M) :
    (φ.moduleSpecΓPullbackIso M).hom ((1 : B) ⊗ₜ[A, φ.hom] m) =
      (Spec.map φ).pullbackSections M ⊤ m := by
  rw [CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
  exact (φ.moduleSpecΓPullback_app_one_tmul M m).trans
    (Scheme.Hom.pullbackSections_apply (Spec.map φ) M ⊤ m).symm

/-- Action of the Frobenius operator on `(affineToFrobeniusModule σ).obj E`: it pulls a global
section back along `Spec σ` and applies the inverse of the global connection isomorphism. -/
theorem affineToFrobeniusModule_obj_frobenius
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData))
    (m : moduleSpecΓFunctor.obj E.sheaf.obj) :
    ((affineToFrobeniusModule σ).obj E).obj.frobenius m =
      moduleSpecΓFunctor.map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
          E.globalIso.inv.hom)
        ((Spec.map σ).pullbackSections E.sheaf.obj ⊤ m) := by
  refine (FrobeniusModuleCat.frobenius_apply ((affineToFrobeniusModule σ).obj E).obj m).trans ?_
  exact congrArg (moduleSpecΓFunctor.map
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
        E.globalIso.inv.hom))
    (moduleSpecΓPullbackIso_hom_one_tmul σ E.sheaf.obj m)

-- Exposed so sheaf projections reduce in the equivalence proofs below.
/-- The quasi-inverse functor sending a finite projective linearized Frobenius module `(M, L)` over
`(R, σ)` to the associated sheaf `M~` with connection isomorphism induced by `L⁻¹`. -/
@[expose]
def frobeniusModuleToAffine :
    (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory ⥤
      RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData) where
  obj M :=
    let hM : Scheme.Modules.isFiniteLocallyFree (Spec R) ((tilde.functor R).obj M.obj.carrier) :=
      (isFiniteLocallyFree_tilde_iff M.obj.carrier).mpr
        (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property)
    let E : FiniteLocallyFreeSheaf (Spec R) := ⟨(tilde.functor R).obj M.obj.carrier, hM⟩
    ofGlobalIso E <|
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree (Spec R))
        ((tilde.functor R).mapIso M.obj.linearization.symm ≪≫
          (tildeFunctorCompPullbackIso σ).symm.app M.obj.carrier ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E).symm)
  map {M N} φ :=
    homMkOfGlobalIso (ObjectProperty.homMk ((tilde.functor R).map φ.hom.hom.f)) <| by
      apply ObjectProperty.hom_ext
      have hlin :
          M.obj.linearization.inv ≫ (ModuleCat.extendScalars σ.hom).map φ.hom.hom.f =
            φ.hom.hom.f ≫ N.obj.linearization.inv := by
        apply (cancel_epi M.obj.linearization.hom).mp
        apply (cancel_mono N.obj.linearization.hom).mp
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using
          FrobeniusModuleCat.map_hom_f_comp_linearization_hom φ.hom
      have hnat := (tildeFunctorCompPullbackIso σ).inv.naturality φ.hom.hom.f
      dsimp only [Functor.comp_map] at hnat
      rw [globalIso_ofGlobalIso, globalIso_ofGlobalIso]
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        ObjectProperty.isoMk_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
        eqToIso.hom, FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← reassoc_of% hnat, ← Category.assoc, ← Functor.map_comp, hlin, Functor.map_comp,
        Category.assoc]
  map_id M := hom_ext <| ObjectProperty.hom_ext _ <| (tilde.functor R).map_id M.obj.carrier
  map_comp f g := hom_ext <| ObjectProperty.hom_ext _ <|
    (tilde.functor R).map_comp f.hom.hom.f g.hom.hom.f

/-- The underlying sheaf isomorphism of the unit of `affineEquivalence`, given directly by
the counit of `tilde.adjunction` to avoid unfolding `finiteProjectiveEquiv`. -/
private def affineEquivalenceUnitSheafIso
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ).obj E).sheaf ≅ E.sheaf :=
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree (Spec R))
    (@asIso _ _ _ _ ((tilde.adjunction (R := R)).counit.app E.sheaf.obj)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent E.sheaf.obj))

private lemma affineEquivalenceUnitSheafIso_hom_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    (affineEquivalenceUnitSheafIso σ E).hom.hom =
      (tilde.adjunction (R := R)).counit.app E.sheaf.obj := by
  simp only [affineEquivalenceUnitSheafIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  rfl

/-- Expansion of the global sections of the left-hand side of `affineEquivalence_unitIso_comm`. -/
private lemma affineEquivalence_unitIso_comm_lhs
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    moduleSpecΓFunctor.map
        (((affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ).obj E).globalIso.hom ≫
          (FiniteLocallyFreeSheaf.pullback (Spec.map σ)).map
            (affineEquivalenceUnitSheafIso σ E).hom).hom =
      moduleSpecΓFunctor.map ((tilde.functor R).map
          (moduleSpecΓFunctor.map
              (E.globalIso.hom.hom ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf)) ≫
            (σ.moduleSpecΓPullbackIso E.sheaf.obj).inv)) ≫
        moduleSpecΓFunctor.map
          ((tildeFunctorCompPullbackIso σ).inv.app (moduleSpecΓFunctor.obj E.sheaf.obj)) ≫
        moduleSpecΓFunctor.map
          ((Scheme.Modules.pullback (Spec.map σ)).map
            ((tilde.adjunction (R := R)).counit.app E.sheaf.obj)) ≫
        moduleSpecΓFunctor.map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm) := by
  dsimp only [Functor.comp_obj, affineToFrobeniusModule, frobeniusModuleToAffine]
  rw [globalIso_ofGlobalIso]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    ObjectProperty.isoMk_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
    eqToIso.hom, FiniteLocallyFreeSheaf.pullback_map_hom, affineEquivalenceUnitSheafIso_hom_hom,
    Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, eqToIso.inv, ObjectProperty.ι_map,
    ← moduleSpecΓFunctor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Compatibility of the counit of `tilde.adjunction` with global connection isomorphisms. -/
private lemma affineEquivalence_unitIso_comm
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ).obj E).globalIso.hom ≫
        (FiniteLocallyFreeSheaf.pullback (Spec.map σ)).map
          (affineEquivalenceUnitSheafIso σ E).hom =
      (affineEquivalenceUnitSheafIso σ E).hom ≫ E.globalIso.hom := by
  let g₁ := (σ.moduleSpecΓPullbackIso E.sheaf.obj).inv
  let g₂ := moduleSpecΓFunctor.map
    (E.globalIso.hom.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf))
  have hunit (M : ModuleCat.{u} R) :
      (tilde.adjunction (R := R)).unit.app M = (tilde.toTildeΓNatIso (R := R)).hom.app M := rfl
  have hnat := (tilde.adjunction (R := R)).unit.naturality (g₂ ≫ g₁)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  have hinv : g₁ ≫ σ.moduleSpecΓPullback.app E.sheaf.obj = 𝟙 _ := by
    dsimp only [g₁]
    rw [← CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
    exact Iso.inv_hom_id _
  apply ObjectProperty.hom_ext
  apply ((tilde.adjunction (R := R)).homEquiv (moduleSpecΓFunctor.obj E.sheaf.obj) _).injective
  refine (Adjunction.homEquiv_unit _ _ _ _).trans ?_
  refine Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm
  refine (congrArg ((tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj E.sheaf.obj) ≫ ·)
    (affineEquivalence_unitIso_comm_lhs σ E)).trans ?_
  rw [← Category.assoc, ← hnat]
  simp only [Category.assoc]
  rw [hunit, ← reassoc_of% (CommRingCat.Hom.moduleSpecΓPullback_app σ E.sheaf.obj),
    reassoc_of% hinv]
  dsimp only [g₂]
  rw [← moduleSpecΓFunctor.map_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact (Category.id_comp _).symm.trans <|
    (congrArg (· ≫ moduleSpecΓFunctor.map E.globalIso.hom.hom)
      ((tilde.adjunction (R := R)).right_triangle_components E.sheaf.obj).symm).trans <|
    (Category.assoc _ _ _).trans <|
    congrArg ((tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj E.sheaf.obj) ≫ ·)
      ((moduleSpecΓFunctor.map_comp _ _).symm.trans (by
        rw [← affineEquivalenceUnitSheafIso_hom_hom σ E]; rfl))

/-- Compatibility of `tilde.toTildeΓNatIso` with Frobenius module linearizations. -/
private lemma affineEquivalence_counitIso_comm
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    (ModuleCat.extendScalars σ.hom).map ((tilde.toTildeΓNatIso (R := R)).app M.obj.carrier).hom ≫
        ((frobeniusModuleToAffine σ ⋙ affineToFrobeniusModule σ).obj M).obj.linearization.hom =
      M.obj.linearization.hom ≫ ((tilde.toTildeΓNatIso (R := R)).app M.obj.carrier).hom := by
  dsimp only [Functor.id_obj, Functor.comp_obj, affineToFrobeniusModule, frobeniusModuleToAffine]
  simp only [Iso.app_hom, Iso.trans_hom, CommRingCat.Hom.moduleSpecΓPullbackIso_hom,
    Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map]
  rw [globalIso_ofGlobalIso,
    reassoc_of% (extendScalars_toTildeΓ_comp_moduleSpecΓPullback σ M.obj.carrier)]
  simp only [ObjectProperty.homMk_hom, ObjectProperty.isoMk_inv, Iso.trans_inv,
    Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv, eqToIso.inv, eqToIso.hom, Category.assoc]
  rw [← moduleSpecΓFunctor.map_comp]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_app_assoc]
  exact ((tilde.toTildeΓNatIso (R := R)).hom.naturality M.obj.linearization.hom).symm

/-- **Affine equivalence for pole-free relative difference connections.** Over `Spec R` with an
endomorphism `σ : R ⟶ R`, pole-free relative difference connections are equivalent to finite
projective linearized Frobenius modules over `(R, σ)`. -/
def affineEquivalence :
    RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData) ≌
      (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory where
  functor := affineToFrobeniusModule σ
  inverse := frobeniusModuleToAffine σ
  unitIso := NatIso.ofComponents
    (fun E ↦ (isoMkOfGlobalIso (affineEquivalenceUnitSheafIso σ E)
      (affineEquivalence_unitIso_comm σ E)).symm)
    fun {E F} f ↦ hom_ext <| ObjectProperty.hom_ext _ <| by
      let ε := (tilde.adjunction (R := R)).counit
      have hn := ε.naturality f.hom.hom.hom
      dsimp only [Functor.comp_map, Functor.id_map] at hn
      have hcancelL (K : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
          ε.app K.sheaf.obj ≫ (affineEquivalenceUnitSheafIso σ K).inv.hom =
            𝟙 ((affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ).obj K).sheaf.obj := by
        rw [← affineEquivalenceUnitSheafIso_hom_hom σ K]
        exact congrArg (fun k ↦ k.hom) (affineEquivalenceUnitSheafIso σ K).hom_inv_id
      have : IsIso (ε.app E.sheaf.obj) :=
        Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent E.sheaf.obj
      let hinv (K : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
          (isoMkOfGlobalIso (affineEquivalenceUnitSheafIso σ K)
            (affineEquivalence_unitIso_comm σ K)).inv.hom.hom.hom =
            (affineEquivalenceUnitSheafIso σ K).inv.hom := rfl
      have hmap : ((frobeniusModuleToAffine σ).map
          ((affineToFrobeniusModule σ).map f)).hom.hom.hom =
          (tilde.functor R).map (moduleSpecΓFunctor.map f.hom.hom.hom) :=
        congrArg (tilde.functor R).map (FrobeniusModuleCat.homMk_hom_f _ _)
      apply (cancel_epi (ε.app E.sheaf.obj)).mp
      simp only [Functor.comp_map, Functor.id_map, Iso.symm_hom,
        ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom]
      rw [hinv E, hinv F, hmap]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (affineEquivalenceUnitSheafIso σ F).inv.hom) hn.symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (hcancelL F)).trans ?_
      refine (Category.comp_id _).trans ?_
      exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (hcancelL E).symm)).trans
        (Category.assoc _ _ _)
  counitIso := NatIso.ofComponents
    (fun M ↦ (ObjectProperty.isoMk _ <| FrobeniusModuleCat.isoMk
      (M := M.obj)
      (N := ((frobeniusModuleToAffine σ ⋙ affineToFrobeniusModule σ).obj M).obj)
      ((tilde.toTildeΓNatIso (R := R)).app M.obj.carrier)
      (affineEquivalence_counitIso_comm σ M)).symm)
    fun {M N} φ ↦ ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by
      simp only [Functor.comp_map, Functor.id_map, ObjectProperty.FullSubcategory.comp_hom,
        FrobeniusModuleCat.comp_hom_f, Iso.symm_hom, affineToFrobeniusModule,
        frobeniusModuleToAffine, ObjectProperty.homMk_hom, FrobeniusModuleCat.homMk_hom_f,
        ObjectProperty.isoMk_inv]
      have hinv (K : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) (he) :
          (FrobeniusModuleCat.isoMk
            (M := K.obj)
            (N := ((frobeniusModuleToAffine σ ⋙ affineToFrobeniusModule σ).obj K).obj)
            ((tilde.toTildeΓNatIso (R := R)).app K.obj.carrier) he).inv.hom.f =
            (tilde.toTildeΓNatIso (R := R)).inv.app K.obj.carrier :=
        (FrobeniusModuleCat.isoMk_inv_hom_f _ he).trans (Iso.app_inv _ _)
      exact (congrArg (fun k ↦ _ ≫ k) (hinv N _)).trans
        (((tilde.toTildeΓNatIso (R := R)).inv.naturality φ.hom.hom.f).trans
          (congrArg (fun k ↦ k ≫ _) (hinv M _).symm))
  functor_unitIso_comp E := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by
    let ε := (tilde.adjunction (R := R)).counit.app E.sheaf.obj
    have hrt : (tilde.toTildeΓNatIso (R := R)).hom.app (moduleSpecΓFunctor.obj E.sheaf.obj) ≫
        moduleSpecΓFunctor.map ε = 𝟙 _ :=
      (tilde.adjunction (R := R)).right_triangle_components E.sheaf.obj
    have hhi : ε ≫ (affineEquivalenceUnitSheafIso σ E).inv.hom =
        𝟙 ((affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ).obj E).sheaf.obj := by
      dsimp only [ε]
      rw [← affineEquivalenceUnitSheafIso_hom_hom σ E]
      exact congrArg (fun k ↦ k.hom) (affineEquivalenceUnitSheafIso σ E).hom_inv_id
    simp only [affineToFrobeniusModule, frobeniusModuleToAffine, NatIso.ofComponents_hom_app,
      ObjectProperty.FullSubcategory.comp_hom, FrobeniusModuleCat.comp_hom_f,
      ObjectProperty.homMk_hom, FrobeniusModuleCat.homMk_hom_f, Iso.symm_hom,
      ObjectProperty.FullSubcategory.id_hom, FrobeniusModuleCat.id_hom_f]
    refine (congrArg (fun k ↦ _ ≫ k) (FrobeniusModuleCat.isoMk_inv_hom_f _ _)).trans ?_
    have hcomp : moduleSpecΓFunctor.map ε ≫
        moduleSpecΓFunctor.map (isoMkOfGlobalIso (affineEquivalenceUnitSheafIso σ E)
          (affineEquivalence_unitIso_comm σ E)).inv.hom.hom.hom =
        𝟙 (moduleSpecΓFunctor.obj
          ((affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ).obj E).sheaf.obj) := by
      rw [isoMkOfGlobalIso_inv_hom_hom, ← moduleSpecΓFunctor.map_comp, hhi]
      exact moduleSpecΓFunctor.map_id _
    have : IsIso ε := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent E.sheaf.obj
    apply (cancel_epi (moduleSpecΓFunctor.map ε)).mp
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hcomp).trans <|
        (Category.id_comp _).trans <| by
          apply (cancel_epi ((tilde.toTildeΓNatIso (R := R)).hom.app
            (moduleSpecΓFunctor.obj E.sheaf.obj))).mp
          rw [Iso.app_inv]
          exact (Iso.hom_inv_id_app (tilde.toTildeΓNatIso (R := R))
            (moduleSpecΓFunctor.obj E.sheaf.obj)).trans hrt.symm

@[simp]
lemma affineEquivalence_functor :
    (affineEquivalence σ).functor = affineToFrobeniusModule σ := (rfl)

@[simp]
lemma affineEquivalence_inverse :
    (affineEquivalence σ).inverse = frobeniusModuleToAffine σ := (rfl)

end Affine

section BaseChange

variable {R S : CommRingCat.{u}} (f : R ⟶ S) (σ : R ⟶ R) (τ : S ⟶ S) (h : σ ≫ f = f ≫ τ)

/-- Compatibility of the inverse global connection isomorphism with `pullbackTop`. -/
private lemma pullbackTop_globalIso_inv_comm
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    (Scheme.Modules.pullbackCompIsoOfCommSq
      (CommSq.mk (by rw [← Spec.map_comp, ← Spec.map_comp, h] :
        Spec.map f ≫ Spec.map σ = Spec.map τ ≫ Spec.map f))).inv.app E.sheaf.obj ≫
        (Scheme.Modules.pullback (Spec.map f)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
            E.globalIso.inv.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm =
      (Scheme.Modules.pullback (Spec.map τ)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map τ)
          ((FiniteLocallyFreeSheaf.pullback (Spec.map f)).obj E.sheaf)).symm ≫
        ((pullbackTop (Spec.map f) (by rw [← Spec.map_comp, ← Spec.map_comp, h])).obj
          E).globalIso.inv.hom := by
  dsimp only [pullbackTop]
  simp only [globalIso_ofGlobalIso, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    pullbackCompIsoOfCommSq_inv_app_hom, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Section-level naturality for pulling back a global section along `Spec σ` and `Spec f` and
applying a morphism `u : σ^* E ⟶ E`. -/
private lemma pullbackSections_commSq_step
    (E : FiniteLocallyFreeSheaf (Spec R)) (m : Γ(E.obj, ⊤))
    (u : (Scheme.Modules.pullback (Spec.map σ)).obj E.obj ⟶ E.obj) :
    let p := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E
    let hsq : CommSq (Spec.map f) (Spec.map τ) (Spec.map σ) (Spec.map f) :=
      CommSq.mk (by rw [← Spec.map_comp, ← Spec.map_comp, h])
    let s₀ := (Spec.map τ).pullbackSections
      ((Scheme.Modules.pullback (Spec.map f)).obj E.obj) ⊤
      ((Spec.map f).pullbackSections E.obj ⊤ m)
    (eqToIso (congrArg moduleSpecΓFunctor.obj p.symm)).hom
        ((Spec.map f).pullbackSections E.obj ⊤
          (moduleSpecΓFunctor.map u ((Spec.map σ).pullbackSections E.obj ⊤ m))) =
      ((Scheme.Modules.pullbackCompIsoOfCommSq hsq).inv.app E.obj ≫
        (Scheme.Modules.pullback (Spec.map f)).map u ≫ eqToHom p.symm).app ⊤ s₀ := by
  intro p hsq s₀
  have he : (eqToIso (congrArg moduleSpecΓFunctor.obj p.symm)).hom =
      moduleSpecΓFunctor.map (eqToHom p.symm) := (eqToHom_map _ p.symm).symm
  have hnat := (Spec.map f).pullbackSections_naturality
    ((Scheme.Modules.pullback (Spec.map σ)).obj E.obj) ⊤ u
    ((Spec.map σ).pullbackSections E.obj ⊤ m)
  have hpb := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections hsq.flip E.obj m
  rw [← Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip hsq E.obj] at hpb
  have h1 := congrArg (fun x ↦
    ((Scheme.Modules.pullback (Spec.map f)).map u ≫ eqToHom p.symm).app ⊤ x) hpb
  refine (congrArg (fun x ↦ (eqToIso (congrArg moduleSpecΓFunctor.obj p.symm)).hom
    ((Spec.map f).pullbackSections E.obj ⊤ x))
    (AlgebraicGeometry.moduleSpecΓFunctor_map_apply u _)).trans ?_
  exact (congrArg (eqToIso (congrArg moduleSpecΓFunctor.obj p.symm)).hom hnat.symm).trans <|
    (ConcreteCategory.congr_hom he _).trans <|
      (AlgebraicGeometry.moduleSpecΓFunctor_map_apply (eqToHom p.symm) _).trans h1.symm

/-- Compatibility of the global-sections base-change isomorphism with the Frobenius operators on
`affineToFrobeniusModule`. -/
private lemma affineToFrobeniusModulePullbackIso_frobenius
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData))
    (m : moduleSpecΓFunctor.obj E.sheaf.obj) :
    (f.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
      eqToIso (congrArg moduleSpecΓFunctor.obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm)).hom
      ((1 : S) ⊗ₜ[R, f.hom] ((affineToFrobeniusModule σ).obj E).obj.frobenius m) =
    ((affineToFrobeniusModule τ).obj
      ((pullbackTop (Spec.map f) (by rw [← Spec.map_comp, ← Spec.map_comp, h])).obj
        E)).obj.frobenius
      ((f.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
        eqToIso (congrArg moduleSpecΓFunctor.obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm)).hom
        ((1 : S) ⊗ₜ[R, f.hom] m)) := by
  let p := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf
  let e : moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map f)).obj E.sheaf.obj) ⟶
      moduleSpecΓFunctor.obj ((FiniteLocallyFreeSheaf.pullback (Spec.map f)).obj E.sheaf).obj :=
    (eqToIso (congrArg moduleSpecΓFunctor.obj p.symm)).hom
  let u := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
    E.globalIso.inv.hom
  let y : moduleSpecΓFunctor.obj E.sheaf.obj := ((affineToFrobeniusModule σ).obj E).obj.frobenius m
  let m' : Γ(E.sheaf.obj, ⊤) := m
  let E' := (pullbackTop (Spec.map f) (by rw [← Spec.map_comp, ← Spec.map_comp, h])).obj E
  let v := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map τ) E'.sheaf).symm ≫
    E'.globalIso.inv.hom
  let s₀ := (Spec.map τ).pullbackSections
    ((Scheme.Modules.pullback (Spec.map f)).obj E.sheaf.obj) ⊤
    ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m')
  have heq := (Spec.map τ).pullbackSections_naturality
    ((Scheme.Modules.pullback (Spec.map f)).obj E.sheaf.obj) ⊤ (eqToHom p.symm)
    ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m')
  have he_app : (eqToHom p.symm).app ⊤ ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m') =
      e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m') :=
    (AlgebraicGeometry.moduleSpecΓFunctor_map_apply (eqToHom p.symm) _).symm.trans
      (ConcreteCategory.congr_hom (eqToHom_map moduleSpecΓFunctor p.symm) _)
  have hstep3 :
      ((Scheme.Modules.pullback (Spec.map τ)).map (eqToHom p.symm) ≫ v).app ⊤ s₀ =
        moduleSpecΓFunctor.map v
          ((Spec.map τ).pullbackSections E'.sheaf.obj ⊤
            (e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m'))) :=
    (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app _ _) s₀).trans <|
      (ConcreteCategory.comp_apply _ _ s₀).trans <|
      (congrArg (v.app ⊤) (heq.trans (congrArg ((Spec.map τ).pullbackSections E'.sheaf.obj ⊤)
        he_app))).trans
      (AlgebraicGeometry.moduleSpecΓFunctor_map_apply v _).symm
  have htmul (z : moduleSpecΓFunctor.obj E.sheaf.obj) :
      (f.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
        eqToIso (congrArg moduleSpecΓFunctor.obj p.symm)).hom ((1 : S) ⊗ₜ[R, f.hom] z) =
      e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ z) :=
    (ModuleCat.comp_apply (f.moduleSpecΓPullbackIso E.sheaf.obj).hom e
      ((1 : S) ⊗ₜ[R, f.hom] z)).trans
      (congrArg e (moduleSpecΓPullbackIso_hom_one_tmul f E.sheaf.obj z))
  refine (htmul y).trans <|
    (congrArg (fun x ↦ e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ x))
      (affineToFrobeniusModule_obj_frobenius σ E m)).trans <|
    (pullbackSections_commSq_step f σ τ h E.sheaf m' u).trans <|
    (congrArg (fun k ↦ k.app ⊤ s₀) (pullbackTop_globalIso_inv_comm f σ τ h E)).trans <|
    hstep3.trans <|
    (affineToFrobeniusModule_obj_frobenius τ E'
      (e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m'))).symm.trans
      (congrArg ((affineToFrobeniusModule τ).obj E').obj.frobenius (htmul m).symm)

/-- Base-change compatibility of `affineToFrobeniusModule` along an intertwining ring homomorphism
`f : R ⟶ S` with `σ ≫ f = f ≫ τ`. -/
private def affineToFrobeniusModulePullbackIso :
    affineToFrobeniusModule σ ⋙
        FrobeniusModuleCat.extendScalarsFiniteProjective f.hom (by
          ext r
          exact congrArg (fun k : R ⟶ S ↦ k.hom r) h) ≅
      pullbackTop (Spec.map f) (by rw [← Spec.map_comp, ← Spec.map_comp, h]) ⋙
        affineToFrobeniusModule τ :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ <| FrobeniusModuleCat.isoMkOfFrobenius
      (f.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
        eqToIso (congrArg moduleSpecΓFunctor.obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm))
      (FrobeniusModuleCat.map_extendScalars_frobenius f.hom _ _ fun m ↦
        affineToFrobeniusModulePullbackIso_frobenius f σ τ h E m))
    fun {X Y} g ↦ ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by
      have hnat :
          (ModuleCat.extendScalars f.hom).map (moduleSpecΓFunctor.map g.hom.hom.hom) ≫
            (f.moduleSpecΓPullbackIso Y.sheaf.obj).hom =
          (f.moduleSpecΓPullbackIso X.sheaf.obj).hom ≫
            moduleSpecΓFunctor.map ((Scheme.Modules.pullback (Spec.map f)).map g.hom.hom.hom) := by
        rw [CommRingCat.Hom.moduleSpecΓPullbackIso_hom, CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
        exact f.moduleSpecΓPullback.naturality g.hom.hom.hom
      have hL : ((affineToFrobeniusModule σ).map g).hom.hom.f =
          moduleSpecΓFunctor.map g.hom.hom.hom := FrobeniusModuleCat.homMk_hom_f _ _
      have hR : ((affineToFrobeniusModule τ).map
          ((pullbackTop (Spec.map f) (by rw [← Spec.map_comp, ← Spec.map_comp, h])).map
            g)).hom.hom.f =
          moduleSpecΓFunctor.map
            ((FiniteLocallyFreeSheaf.pullback (Spec.map f)).map g.hom.hom).hom :=
        FrobeniusModuleCat.homMk_hom_f _ _
      have hiso (K : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
          (f.moduleSpecΓPullbackIso K.sheaf.obj ≪≫
            eqToIso (congrArg moduleSpecΓFunctor.obj
              (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) K.sheaf).symm)).hom =
          (f.moduleSpecΓPullbackIso K.sheaf.obj).hom ≫
            moduleSpecΓFunctor.map
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) K.sheaf).symm) :=
        (Iso.trans_hom _ _).trans (congrArg ((f.moduleSpecΓPullbackIso K.sheaf.obj).hom ≫ ·)
          (eqToHom_map moduleSpecΓFunctor _).symm)
      simp only [Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
        FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.extendScalarsFiniteProjective_map_hom,
        FrobeniusModuleCat.extendScalars_map_hom_f, ObjectProperty.isoMk_hom,
        ObjectProperty.homMk_hom, FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f, hL, hR,
        FiniteLocallyFreeSheaf.pullback_map_hom]
      let pX := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) X.sheaf
      let kX := (Scheme.Modules.pullback (Spec.map f)).map g.hom.hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) Y.sheaf).symm
      have hcancel : kX = eqToHom pX.symm ≫ (eqToHom pX ≫ kX) :=
        ((Category.id_comp kX).symm.trans
          (congrArg (· ≫ kX) (eqToHom_trans pX.symm pX).symm)).trans
          (Category.assoc _ _ _)
      exact (congrArg (_ ≫ ·) (hiso Y)).trans <|
        ((reassoc_of% hnat) _).trans <|
        (congrArg ((f.moduleSpecΓPullbackIso X.sheaf.obj).hom ≫ ·)
          ((moduleSpecΓFunctor.map_comp _ _).symm.trans <|
            (congrArg moduleSpecΓFunctor.map hcancel).trans
            (moduleSpecΓFunctor.map_comp _ _))).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hiso X).symm)

/-- Base-change compatibility of `affineEquivalence` along an intertwining ring homomorphism
`f : R ⟶ S` with `σ ≫ f = f ≫ τ`. -/
def affineEquivalencePullbackIso :
    (affineEquivalence σ).functor ⋙
        FrobeniusModuleCat.extendScalarsFiniteProjective f.hom (by
          ext r
          exact congrArg (fun k : R ⟶ S ↦ k.hom r) h) ≅
      pullbackTop (Spec.map f) (by rw [← Spec.map_comp, ← Spec.map_comp, h]) ⋙
        (affineEquivalence τ).functor :=
  affineToFrobeniusModulePullbackIso f σ τ h

end BaseChange

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
