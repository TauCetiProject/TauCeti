/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Identity and composite relative difference connections

Let `U₁` and `U₂` be the open complements of the pole ideals `I₁` and `I₂`.
Composing a connection for `σ₁` with the pullback of a connection for `σ₂` along `σ₁`
gives a connection for `σ₁ ≫ σ₂` on `U₁ ∩ σ₁⁻¹(U₂)`, the complement of
`V(I₁ * I₂.comap σ₁)`. When both factors define effective Cartier divisors, this product
defines the divisor sum `D₁ + σ₁^* D₂`.

The identity connection on a finite locally free sheaf is induced by the pullback
comparison for the identity shift.
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf
open Scheme.IdealSheafData

universe u

noncomputable section

/-! ### Identity connections -/

section Identity

variable {X : Scheme.{u}}

/-- The canonical connection isomorphism `E|_U ≅ ((𝟙 X)^* E)|_U` induced by `pullbackId X`. -/
def idIso (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E) :=
  (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).mapIso
    ((FiniteLocallyFreeSheaf.pullbackId X).symm.app E)

lemma idIso_hom (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    (idIso I E).hom =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackId X).inv.app E) :=
  (rfl)

/-- The canonical identity connection is natural in the underlying sheaf. -/
lemma idIso_comm (I : X.IdealSheafData) {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    (idIso I E).hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map f ≫
        (idIso I F).hom := by
  rw [idIso_hom, idIso_hom]
  exact ((Functor.whiskerRight (FiniteLocallyFreeSheaf.pullbackId X).inv
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl))).naturality f).symm

/-- Every finite locally free sheaf carries a canonical relative difference connection for the
identity shift `𝟙 X` over any pole ideal `I`. -/
-- The underlying sheaf must reduce in the type of `ofId_map_hom`.
@[expose]
def ofId (X : Scheme.{u}) (I : X.IdealSheafData) :
    FiniteLocallyFreeSheaf X ⥤ RelativeDifferenceConnection (𝟙 X) I where
  obj E := mk E (idIso I E)
  map {E F} f := homMk f (by rw [mk_iso, mk_iso]; exact idIso_comm I f)
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- The object of the identity-connection functor has the canonical identity isomorphism. -/
@[simp]
lemma ofId_obj (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    (ofId X I).obj E = mk E (idIso I E) := by
  unfold ofId
  rfl

/-- The underlying sheaf of the canonical identity connection. -/
lemma ofId_obj_sheaf (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    ((ofId X I).obj E).sheaf = E :=
  congrArg sheaf (ofId_obj I E)

/-- The underlying map of a morphism between canonical identity connections. -/
@[simp]
lemma ofId_map_hom (I : X.IdealSheafData) {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    ((ofId X I).map f).hom.hom = f := (rfl)

/-- Endowing a sheaf with its identity connection and then forgetting gives the identity. -/
@[simp] lemma ofId_comp_forget (X : Scheme.{u}) (I : X.IdealSheafData) :
    ofId X I ⋙ forget (𝟙 X) I = 𝟭 (FiniteLocallyFreeSheaf X) := (rfl)

/-- Every sheaf morphism between the underlying sheaves of identity connections is horizontal. -/
instance ofId_full (X : Scheme.{u}) (I : X.IdealSheafData) : (ofId X I).Full := by
  have : (ofId X I ⋙ forget (𝟙 X) I).Full := ofId_comp_forget X I ▸ inferInstance
  exact Functor.Full.of_comp_faithful _ (forget (𝟙 X) I)

instance ofId_faithful (X : Scheme.{u}) (I : X.IdealSheafData) : (ofId X I).Faithful :=
  Functor.Faithful.of_comp_eq (ofId_comp_forget X I)

instance ofId_additive (X : Scheme.{u}) (I : X.IdealSheafData) : (ofId X I).Additive where
  map_add := hom_ext rfl

end Identity

/-! ### Composing two shifts -/

section Composition

variable {X : Scheme.{u}}

/-- Restrict `f` from `U_I ∩ f⁻¹(U_J)` to `U_J`, where `U_I` and `U_J` are the open
complements of `I` and `J`. -/
def compRes {Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    Scheme.Opens.toScheme (I * J.comap f).support.compl ⟶ Scheme.Opens.toScheme J.support.compl :=
  f.resLE J.support.compl (I * J.comap f).support.compl
    (compl_support_mul_comap_le_preimage_right f I J)

/-- The restriction square for the first shift in a composite. -/
lemma compRes_commSq {Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    CommSq (compRes f I J) (Scheme.Opens.ι (I * J.comap f).support.compl)
      (Scheme.Opens.ι J.support.compl) f :=
  ⟨Scheme.Hom.resLE_comp_ι f _⟩

/-- The composite connection isomorphism `E|_U ≅ ((σ₁ ≫ σ₂)^* E)|_U` on the complement `U` of
`V(I₁ * I₂.comap σ₁)` obtained by composing `e₁` with `σ₁^* e₂`. -/
def compIso {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E : FiniteLocallyFreeSheaf X}
    (e₁ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E))
    (e₂ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) :
    (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).obj E) :=
  let h₁ := compl_support_mul_le_left I₁ (I₂.comap σ₁)
  let r₂ := compRes σ₁ I₁ I₂
  let sq₂ := compRes_commSq σ₁ I₁ I₂
  enlargeIso σ₁ h₁ (mk E e₁) ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).symm.app E ≪≫
    (FiniteLocallyFreeSheaf.pullback r₂).mapIso e₂ ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).app
      ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) ≪≫
    (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂).app E)

/-- Explicit formula for the forward arrow of `compIso`. -/
lemma compIso_hom {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E : FiniteLocallyFreeSheaf X}
    (e₁ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E))
    (e₂ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) :
    let h₁ := compl_support_mul_le_left I₁ (I₂.comap σ₁)
    let r₂ := compRes σ₁ I₁ I₂
    let sq₂ := compRes_commSq σ₁ I₁ I₂
    (compIso e₁ e₂).hom =
      (enlargeIso σ₁ h₁ (mk E e₁)).hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).inv.app E ≫
      (FiniteLocallyFreeSheaf.pullback r₂).map e₂.hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).hom.app
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) ≫
      (FiniteLocallyFreeSheaf.pullback
          (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂).hom.app E) :=
  (rfl)

/-- A morphism intertwining both factor connections intertwines their composite `compIso`. -/
lemma compIso_comm {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E F : FiniteLocallyFreeSheaf X}
    {e₁E : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)}
    {e₁F : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj F)}
    {e₂E : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)}
    {e₂F : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj F)}
    (f : E ⟶ F)
    (h₁f : e₁E.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₁).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map f ≫ e₁F.hom)
    (h₂f : e₂E.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₂).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map f ≫ e₂F.hom) :
    (compIso e₁E e₂E).hom ≫
        (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).map f) =
      (FiniteLocallyFreeSheaf.pullback
          (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map f ≫
        (compIso e₁F e₂F).hom := by
  let h₁ := compl_support_mul_le_left I₁ (I₂.comap σ₁)
  let U := (I₁ * I₂.comap σ₁).support.compl
  let r₂ := compRes σ₁ I₁ I₂
  let sq₂ := compRes_commSq σ₁ I₁ I₂
  let c := FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂
  let d := FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂
  have hstep₁ := (enlarge_comm_iff σ₁ h₁ (E := mk E e₁E) (F := mk F e₁F) f).mpr
    (congrArg (FiniteLocallyFreeSheaf.pullback (X.homOfLE h₁)).map
      (by simpa only [mk_iso] using h₁f))
  have hstep₂ :
      (c.inv.app E ≫ (FiniteLocallyFreeSheaf.pullback r₂).map e₂E.hom ≫
          c.hom.app ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map ((FiniteLocallyFreeSheaf.pullback σ₂).map f)) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map f) ≫
        (c.inv.app F ≫ (FiniteLocallyFreeSheaf.pullback r₂).map e₂F.hom ≫
          c.hom.app ((FiniteLocallyFreeSheaf.pullback σ₂).obj F)) := by
    refine (NatIso.naturality_conj_iff c.symm
      (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ₂) c)
      ((FiniteLocallyFreeSheaf.pullback r₂).map e₂E.hom)
      ((FiniteLocallyFreeSheaf.pullback r₂).map e₂F.hom) f).mpr ?_
    exact ((FiniteLocallyFreeSheaf.pullback r₂).map_commSq (CommSq.mk h₂f)).w
  have hstep₃ :
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map (d.hom.app E) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map ((FiniteLocallyFreeSheaf.pullback σ₂).map f)) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map (d.hom.app F) := by
    exact ((Functor.whiskerRight d.hom
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U))).naturality f).symm
  simp only [compIso_hom, Category.assoc]
  rw [hstep₃, reassoc_of% hstep₂, reassoc_of% hstep₁]

private lemma compIso_idIso_right_aux {σ : X ⟶ X} {I : X.IdealSheafData}
    (J : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :
    let U := (I * J.comap σ).support.compl
    let r₂ := compRes σ I J
    let sq₂ := compRes_commSq σ I J
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).inv.app E.sheaf ≫
      (FiniteLocallyFreeSheaf.pullback r₂).map (idIso J E.sheaf).hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).hom.app
        ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
        ((FiniteLocallyFreeSheaf.pullbackComp σ (𝟙 X)).hom.app E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
        ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
            (Category.comp_id σ))).hom.app E.sheaf) = 𝟙 _ := by
  let U := (I * J.comap σ).support.compl
  let sq₂ := compRes_commSq σ I J
  have h := NatIso.naturality_1 (pullbackCompIsoOfCommSq sq₂)
    ((FiniteLocallyFreeSheaf.pullbackId X).inv.app E.sheaf)
  simp only [Functor.comp_map, Functor.id_obj] at h
  dsimp only
  rw [idIso_hom, reassoc_of% h, ← Functor.map_comp, ← Functor.map_comp]
  simp only [eqToIso.hom, eqToHom_app, pullbackComp_id_hom]
  exact (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map_id _

/-- Composing a connection `E` with the identity connection `idIso J E.sheaf` on the right
recovers the enlargement of `E` along `I * J.comap σ`, up to `σ ≫ 𝟙 X = σ`. -/
@[reassoc (attr := simp)]
theorem compIso_idIso_right_hom {σ : X ⟶ X} {I : X.IdealSheafData}
    (J : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :
    (compIso E.iso (idIso J E.sheaf)).hom ≫
        eqToHom (congrArg (fun k ↦ (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I * J.comap σ).support.compl)).obj
              ((FiniteLocallyFreeSheaf.pullback k).obj E.sheaf)) (Category.comp_id σ)) =
      (enlargeIso σ (compl_support_mul_le_left I (J.comap σ)) E).hom := by
  rw [compIso_hom]
  simp only [Category.assoc]
  have h := compIso_idIso_right_aux J E
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map] at h
  rw [h, Category.comp_id]
  simp only [enlargeIso_hom, mk_iso]

variable {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}

/-- Pairs of relative difference connections on the same sheaf, with maps horizontal for both
connections. -/
abbrev Pair (σ₁ σ₂ : X ⟶ X) (I₁ I₂ : X.IdealSheafData) :=
  ObjectProperty.FullSubcategory (C :=
    Inserter (forget σ₁ I₁ ⋙ FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl))
      (forget σ₁ I₁ ⋙ FiniteLocallyFreeSheaf.pullback σ₂ ⋙
        FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)))
    (fun P ↦ IsIso P.hom)

/-- Assemble a pair from its first connection and the second connection isomorphism. -/
abbrev Pair.mk (E : RelativeDifferenceConnection σ₁ I₁)
    (e : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E.sheaf ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E.sheaf)) :
    Pair σ₁ σ₂ I₁ I₂ :=
  ⟨{ obj := E, hom := e.hom }, e.isIso_hom⟩

/-- The first connection in a pair. -/
abbrev Pair.fst (P : Pair σ₁ σ₂ I₁ I₂) : RelativeDifferenceConnection σ₁ I₁ :=
  P.obj.obj

/-- Projecting the first connection of a constructed pair recovers that connection. -/
@[simp] lemma Pair.mk_fst (E : RelativeDifferenceConnection σ₁ I₁)
    (e : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E.sheaf ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E.sheaf)) :
    (Pair.mk (σ₂ := σ₂) (I₂ := I₂) E e).fst = E := (rfl)

/-- The isomorphism defining the second connection in a pair. -/
def Pair.sndIso (P : Pair σ₁ σ₂ I₁ I₂) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj P.fst.sheaf ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj P.fst.sheaf) :=
  @asIso _ _ _ _ P.obj.hom P.property

/-- The arrow of the second connection is the structural arrow of the inserter. -/
lemma Pair.sndIso_hom (P : Pair σ₁ σ₂ I₁ I₂) : P.sndIso.hom = P.obj.hom := by
  unfold Pair.sndIso
  rfl

@[simp] lemma Pair.mk_sndIso (E : RelativeDifferenceConnection σ₁ I₁)
    (e : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E.sheaf ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E.sheaf)) :
    (Pair.mk (σ₂ := σ₂) (I₂ := I₂) E e).sndIso = e := by
  apply Iso.ext
  rw [Pair.sndIso_hom]

/-- The underlying sheaf map of a morphism between pairs. -/
abbrev Pair.Hom.sheafHom {P Q : Pair σ₁ σ₂ I₁ I₂} (f : P ⟶ Q) :
    P.fst.sheaf ⟶ Q.fst.sheaf :=
  f.hom.hom.hom.hom

/-- The identity on a pair has the identity underlying sheaf map. -/
@[simp] lemma Pair.Hom.sheafHom_id (P : Pair σ₁ σ₂ I₁ I₂) :
    Pair.Hom.sheafHom (𝟙 P) = 𝟙 P.fst.sheaf := (rfl)

/-- Composition of morphisms of pairs composes their underlying sheaf maps. -/
@[simp] lemma Pair.Hom.sheafHom_comp {P Q R : Pair σ₁ σ₂ I₁ I₂} (f : P ⟶ Q) (g : Q ⟶ R) :
    Pair.Hom.sheafHom (f ≫ g) = Pair.Hom.sheafHom f ≫ Pair.Hom.sheafHom g := (rfl)

/-- A morphism of pairs intertwines the first connection isomorphisms. -/
@[reassoc] lemma Pair.Hom.comm_fst {P Q : Pair σ₁ σ₂ I₁ I₂} (f : P ⟶ Q) :
    P.fst.iso.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₁).map (Pair.Hom.sheafHom f)) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map
        (Pair.Hom.sheafHom f) ≫ Q.fst.iso.hom :=
  RelativeDifferenceConnection.comm f.hom.hom

/-- A morphism of pairs intertwines the second connection isomorphisms. -/
@[reassoc] lemma Pair.Hom.comm_snd {P Q : Pair σ₁ σ₂ I₁ I₂} (f : P ⟶ Q) :
    P.sndIso.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₂).map (Pair.Hom.sheafHom f)) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
        (Pair.Hom.sheafHom f) ≫ Q.sndIso.hom := by
  simp only [Pair.sndIso_hom]
  exact f.hom.comm.symm

/-- A morphism of pairs is determined by its map of underlying sheaves. -/
@[ext] lemma Pair.hom_ext {P Q : Pair σ₁ σ₂ I₁ I₂} {f g : P ⟶ Q}
    (h : Pair.Hom.sheafHom f = Pair.Hom.sheafHom g) : f = g :=
  ObjectProperty.hom_ext _ (Inserter.hom_ext (RelativeDifferenceConnection.hom_ext h))

/-- A map of sheaves horizontal for both connections gives a morphism of pairs. -/
abbrev Pair.homMk {P Q : Pair σ₁ σ₂ I₁ I₂} (f : P.fst ⟶ Q.fst)
    (h : P.sndIso.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₂).map f.hom.hom) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map f.hom.hom ≫
        Q.sndIso.hom) :
    P ⟶ Q :=
  ObjectProperty.homMk ⟨f, by
    simp only [Pair.sndIso_hom] at h
    -- Expand the two composite functors of the inserter to expose their underlying sheaf maps.
    change (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map f.hom.hom ≫
      Q.obj.hom = P.obj.hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ₂).map f.hom.hom)
    exact h.symm⟩

/-- The underlying sheaf map of a pair morphism constructed from a horizontal map. -/
@[simp] lemma Pair.homMk_sheafHom {P Q : Pair σ₁ σ₂ I₁ I₂} (f : P.fst ⟶ Q.fst) (h) :
    Pair.Hom.sheafHom (Pair.homMk f h) = f.hom.hom := (rfl)

/-- Forget both connections in a pair, retaining their common underlying sheaf. -/
-- Expose the object projection for the type of `Pair.forget_map`.
@[expose]
def Pair.forget (σ₁ σ₂ : X ⟶ X) (I₁ I₂ : X.IdealSheafData) :
    Pair σ₁ σ₂ I₁ I₂ ⥤ FiniteLocallyFreeSheaf X :=
  ObjectProperty.ι _ ⋙ Inserter.proj _ _ ⋙ RelativeDifferenceConnection.forget σ₁ I₁

/-- The forgetful functor recovers the common underlying sheaf. -/
@[simp] lemma Pair.forget_obj (P : Pair σ₁ σ₂ I₁ I₂) :
    (Pair.forget σ₁ σ₂ I₁ I₂).obj P = P.fst.sheaf := (rfl)

/-- The forgetful functor recovers the common underlying sheaf map. -/
@[simp] lemma Pair.forget_map {P Q : Pair σ₁ σ₂ I₁ I₂} (f : P ⟶ Q) :
    (Pair.forget σ₁ σ₂ I₁ I₂).map f = Pair.Hom.sheafHom f := (rfl)

instance Pair.forget_faithful (σ₁ σ₂ : X ⟶ X) (I₁ I₂ : X.IdealSheafData) :
    (Pair.forget σ₁ σ₂ I₁ I₂).Faithful := by
  unfold Pair.forget
  infer_instance

/-- Compose two relative difference connections over the same sheaf. A horizontal map for both
connections gives the same underlying sheaf map between their composites. -/
-- The underlying sheaf must reduce in the type of `comp_map_hom`.
@[expose]
def comp (σ₁ σ₂ : X ⟶ X) (I₁ I₂ : X.IdealSheafData) :
    Pair σ₁ σ₂ I₁ I₂ ⥤ RelativeDifferenceConnection (σ₁ ≫ σ₂) (I₁ * I₂.comap σ₁) where
  obj P := mk P.fst.sheaf (compIso P.fst.iso P.sndIso)
  map {P Q} f := homMk (Pair.Hom.sheafHom f) (by
    simp only [mk_iso]
    exact compIso_comm _ (Pair.Hom.comm_fst f) (Pair.Hom.comm_snd f))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- The composite connection has the common underlying sheaf and the composite isomorphism. -/
@[simp]
lemma comp_obj (P : Pair σ₁ σ₂ I₁ I₂) :
    (comp σ₁ σ₂ I₁ I₂).obj P = mk P.fst.sheaf (compIso P.fst.iso P.sndIso) := by
  unfold comp
  rfl

/-- The composite connection has the same underlying sheaf as the pair. -/
lemma comp_obj_sheaf (P : Pair σ₁ σ₂ I₁ I₂) :
    ((comp σ₁ σ₂ I₁ I₂).obj P).sheaf = P.fst.sheaf := by
  unfold comp
  rfl

/-- Composition acts on a horizontal morphism by its common underlying sheaf map. -/
@[simp]
lemma comp_map_hom {P Q : Pair σ₁ σ₂ I₁ I₂} (f : P ⟶ Q) :
    ((comp σ₁ σ₂ I₁ I₂).map f).hom.hom = Pair.Hom.sheafHom f := (rfl)

/-- Forgetting the composite gives the common underlying sheaf of the pair. -/
@[simp] lemma comp_comp_forget (σ₁ σ₂ : X ⟶ X) (I₁ I₂ : X.IdealSheafData) :
    comp σ₁ σ₂ I₁ I₂ ⋙ forget (σ₁ ≫ σ₂) (I₁ * I₂.comap σ₁) = Pair.forget σ₁ σ₂ I₁ I₂ := (rfl)

instance comp_faithful (σ₁ σ₂ : X ⟶ X) (I₁ I₂ : X.IdealSheafData) :
    (comp σ₁ σ₂ I₁ I₂).Faithful :=
  Functor.Faithful.of_comp_eq (comp_comp_forget σ₁ σ₂ I₁ I₂)

end Composition

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
