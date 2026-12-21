/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence

/-!
# Morphisms of finite locally free sheaves on opens

This file compares morphisms between pullbacks of finite locally free sheaves with their
underlying module morphisms. It defines restriction to smaller opens and pullback along
scheme morphisms, with computation rules for their interaction and for equivariant squares.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Opens (ι)
open Scheme.Modules (pullbackCompIsoOfCommSq_conjugate_cube)

universe u

namespace FiniteLocallyFreeSheaf

section OpenHom

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}

section ModuleHom

variable {Y : Scheme.{u}} {j : Y ⟶ X}

/-- View a morphism between pullbacks of finite locally free sheaves as a morphism of
the corresponding pullbacks in the category of modules. -/
def toModuleHom (f : (pullback j).obj E ⟶ (pullback j).obj F) :
    (Scheme.Modules.pullback j).obj E.obj ⟶ (Scheme.Modules.pullback j).obj F.obj :=
  eqToHom (pullback_obj_obj j E).symm ≫ f.hom ≫ eqToHom (pullback_obj_obj j F)

/-- Morphisms between pullbacks agree if their underlying module morphisms agree. -/
theorem hom_ext_of_toModuleHom_eq {f g : (pullback j).obj E ⟶ (pullback j).obj F}
    (h : toModuleHom f = toModuleHom g) : f = g := ObjectProperty.hom_ext _ <| by
  simpa [toModuleHom] using congrArg (fun k ↦ eqToHom (pullback_obj_obj j E)
    ≫ k ≫ eqToHom (pullback_obj_obj j F).symm) h

@[simp] theorem toModuleHom_id (E : FiniteLocallyFreeSheaf X) :
    toModuleHom (𝟙 ((pullback j).obj E)) = 𝟙 _ := by
  simp [toModuleHom]

@[simp] theorem toModuleHom_comp {G : FiniteLocallyFreeSheaf X}
    (f : (pullback j).obj E ⟶ (pullback j).obj F)
    (g : (pullback j).obj F ⟶ (pullback j).obj G) :
    toModuleHom (f ≫ g) = toModuleHom f ≫ toModuleHom g := by simp [toModuleHom]

@[simp] theorem toModuleHom_map (f : E ⟶ F) :
    toModuleHom ((pullback j).map f) = (Scheme.Modules.pullback j).map f.hom := by
  simp [toModuleHom, pullback_map_hom]

end ModuleHom

variable {U : X.Opens}

section Restrict

variable {V : X.Opens}

/-- Restrict a morphism of finite locally free sheaves from an open `U` to a smaller open `V`. -/
def restrictOpenHom (h : V ≤ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι V)).obj E ⟶ (pullback (ι V)).obj F :=
  let c := (eqToIso (congrArg (fun k ↦ pullback k) (X.homOfLE_ι h))).symm ≪≫
    (pullbackComp (X.homOfLE h) (ι U)).symm
  c.hom.app E ≫ (pullback (X.homOfLE h)).map f ≫ c.inv.app F

/-- Restriction is conjugation of the pullback map by the comparison for a composite. -/
theorem restrictOpenHom_def (h : V ≤ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom h f =
      let c := (eqToIso (congrArg (fun k ↦ pullback k) (X.homOfLE_ι h))).symm ≪≫
        (pullbackComp (X.homOfLE h) (ι U)).symm
      c.hom.app E ≫ (pullback (X.homOfLE h)).map f ≫ c.inv.app F := (rfl)

theorem toModuleHom_restrictOpenHom (h : V ≤ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    toModuleHom (restrictOpenHom h f) =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj E.obj) (X.homOfLE_ι h).symm) ≫
        (Scheme.Modules.pullbackComp (X.homOfLE h) (ι U)).inv.app E.obj ≫
        (Scheme.Modules.pullback (X.homOfLE h)).map (toModuleHom f) ≫
        (Scheme.Modules.pullbackComp (X.homOfLE h) (ι U)).hom.app F.obj ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj F.obj) (X.homOfLE_ι h)) := by
  simp only [restrictOpenHom, toModuleHom, ObjectProperty.FullSubcategory.comp_hom,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Iso.trans_inv, Iso.symm_inv,
    pullback_map_hom, pullbackComp_app_hom_hom, pullbackComp_inv_app_hom, eqToIso.hom,
    eqToIso.inv, eqToHom_app, ObjectProperty.eqToHom_hom, Category.assoc, eqToHom_trans_assoc,
    Functor.map_comp, eqToHom_map, eqToHom_trans]

@[simp] lemma restrictOpenHom_rfl (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom le_rfl f = f :=
  hom_ext_of_toModuleHom_eq <| (toModuleHom_restrictOpenHom le_rfl f).trans <|
  Scheme.Modules.pullbackComp_conjugate_id (ι U) (X.homOfLE le_rfl)
    (Scheme.homOfLE_rfl X U) (X.homOfLE_ι le_rfl) (toModuleHom f)
@[simp] lemma restrictOpenHom_trans {W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom h₂ (restrictOpenHom h₁ f) = restrictOpenHom (h₂.trans h₁) f :=
  hom_ext_of_toModuleHom_eq <| by
  rw [toModuleHom_restrictOpenHom, toModuleHom_restrictOpenHom, toModuleHom_restrictOpenHom]
  exact Scheme.Modules.pullbackComp_conjugate_comp (ι U) (ι V) (ι W) (X.homOfLE h₁) (X.homOfLE h₂)
    (X.homOfLE (h₂.trans h₁)) (X.homOfLE_ι h₁) (X.homOfLE_ι h₂) (X.homOfLE_homOfLE h₂ h₁)
    (X.homOfLE_ι (h₂.trans h₁)) (toModuleHom f)
@[simp] lemma restrictOpenHom_id (h : V ≤ U) (E : FiniteLocallyFreeSheaf X) :
    restrictOpenHom h (𝟙 ((pullback (ι U)).obj E)) = 𝟙 _ := by simp [restrictOpenHom]
@[simp] lemma restrictOpenHom_comp (h : V ≤ U) {G : FiniteLocallyFreeSheaf X}
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    (g : (pullback (ι U)).obj F ⟶ (pullback (ι U)).obj G) :
    restrictOpenHom h (f ≫ g) = restrictOpenHom h f ≫ restrictOpenHom h g := by
  simp [restrictOpenHom]

instance (h : V ≤ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    IsIso (restrictOpenHom h f) :=
  ⟨restrictOpenHom h (inv f), by rw [← restrictOpenHom_comp, IsIso.hom_inv_id, restrictOpenHom_id],
    by rw [← restrictOpenHom_comp, IsIso.inv_hom_id, restrictOpenHom_id]⟩

@[simp] lemma restrictOpenHom_inv (h : V ≤ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    restrictOpenHom h (inv f) = inv (restrictOpenHom h f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← restrictOpenHom_comp, IsIso.hom_inv_id, restrictOpenHom_id]

@[simp] lemma restrictOpenHom_map (h : V ≤ U) (f : E ⟶ F) :
    restrictOpenHom h ((pullback (ι U)).map f) = (pullback (ι V)).map f := by
  let c := (eqToIso (congrArg (fun k ↦ pullback k) (X.homOfLE_ι h))).symm ≪≫
    (pullbackComp (X.homOfLE h) (ι U)).symm
  exact NatIso.naturality_2 c f
/-- Restriction is injective when pullback along the inclusion is faithful. -/
theorem restrictOpenHom_injective (h : V ≤ U) [(pullback (X.homOfLE h)).Faithful] :
    Function.Injective (restrictOpenHom (E := E) (F := F) h) := by
  intro f g hfg
  simp only [restrictOpenHom, cancel_epi, cancel_mono] at hfg
  exact (pullback (X.homOfLE h)).map_injective hfg

/-- Restriction to the complement of an effective Cartier divisor is injective. -/
theorem restrictOpenHom_injective_of_isEffectiveCartier {K : X.IdealSheafData}
    (h : K.support.compl ≤ U) (hK : K.IsEffectiveCartier) :
    Function.Injective (restrictOpenHom (E := E) (F := F) h) := by
  have := pullback_homOfLE_faithful_of_isEffectiveCartier h hK
  exact restrictOpenHom_injective h

end Restrict

section PullbackHom

variable {X' : Scheme.{u}} (g : X' ⟶ X) {V : X'.Opens}

/-- Pull back a morphism of finite locally free sheaves on `U ⊆ X` along `g : X' ⟶ X` to an open
`V ⊆ g⁻¹ U`. -/
def pullbackOpenHom (hle : V ≤ g ⁻¹ᵁ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι V)).obj ((pullback g).obj E) ⟶ (pullback (ι V)).obj ((pullback g).obj F) :=
  let c := (pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).symm
  c.hom.app E ≫ (pullback (g.resLE U V hle)).map f ≫ c.inv.app F

/-- Pullback on opens is conjugation by the comparison for the restriction square. -/
theorem pullbackOpenHom_def (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom g hle f =
      let c := (pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).symm
      c.hom.app E ≫ (pullback (g.resLE U V hle)).map f ≫ c.inv.app F := (rfl)

theorem toModuleHom_pullbackOpenHom (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    toModuleHom (pullbackOpenHom g hle f) =
      (Scheme.Modules.pullback (ι V)).map (eqToHom (pullback_obj_obj g E)) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).inv.app E.obj ≫
        (Scheme.Modules.pullback (g.resLE U V hle)).map (toModuleHom f) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).hom.app F.obj ≫
        (Scheme.Modules.pullback (ι V)).map (eqToHom (pullback_obj_obj g F).symm) := by
  simp only [pullbackOpenHom, toModuleHom, ObjectProperty.FullSubcategory.comp_hom,
    Iso.symm_hom, Iso.symm_inv, pullback_map_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    pullbackCompIsoOfCommSq_hom_app_hom, Category.assoc, eqToHom_trans_assoc, Functor.map_comp,
    eqToHom_map, eqToHom_trans]

@[simp] lemma pullbackOpenHom_id (hle : V ≤ g ⁻¹ᵁ U) (E : FiniteLocallyFreeSheaf X) :
    pullbackOpenHom g hle (𝟙 ((pullback (ι U)).obj E)) = 𝟙 _ := by simp [pullbackOpenHom]
@[simp] lemma pullbackOpenHom_comp (hle : V ≤ g ⁻¹ᵁ U) {G : FiniteLocallyFreeSheaf X}
    (f₁ : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    (f₂ : (pullback (ι U)).obj F ⟶ (pullback (ι U)).obj G) :
    pullbackOpenHom g hle (f₁ ≫ f₂) = pullbackOpenHom g hle f₁ ≫ pullbackOpenHom g hle f₂ := by
  simp [pullbackOpenHom]

instance (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    IsIso (pullbackOpenHom g hle f) :=
  ⟨pullbackOpenHom g hle (inv f),
    by rw [← pullbackOpenHom_comp, IsIso.hom_inv_id, pullbackOpenHom_id],
    by rw [← pullbackOpenHom_comp, IsIso.inv_hom_id, pullbackOpenHom_id]⟩

@[simp] lemma pullbackOpenHom_inv (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    pullbackOpenHom g hle (inv f) = inv (pullbackOpenHom g hle f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← pullbackOpenHom_comp, IsIso.hom_inv_id, pullbackOpenHom_id]

@[simp] lemma pullbackOpenHom_map (hle : V ≤ g ⁻¹ᵁ U) (f : E ⟶ F) :
    pullbackOpenHom g hle ((pullback (ι U)).map f) = (pullback (ι V)).map ((pullback g).map f) := by
  exact NatIso.naturality_2 (pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).symm f
@[simp] lemma restrictOpenHom_pullbackOpenHom {V' : X'.Opens} (hV : V' ≤ V) (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom hV (pullbackOpenHom g hle f) = pullbackOpenHom g (hV.trans hle) f :=
  hom_ext_of_toModuleHom_eq <| by
    rw [toModuleHom_restrictOpenHom, toModuleHom_pullbackOpenHom, toModuleHom_pullbackOpenHom]
    have hnat_l := (Scheme.Modules.pullbackComp (X'.homOfLE hV) (ι V)).inv.naturality
      (eqToHom (pullback_obj_obj g E))
    have hnat_r := (Scheme.Modules.pullbackComp (X'.homOfLE hV) (ι V)).hom.naturality
      (eqToHom (pullback_obj_obj g F).symm)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_l hnat_r
    have hcore := Scheme.Modules.pullbackCompIsoOfCommSq_conjugate_paste g
      (X.homOfLE_ι (le_refl U)) (X'.homOfLE_ι hV)
      ⟨by rw [Scheme.homOfLE_rfl, Category.comp_id, Scheme.Hom.map_resLE]⟩
      ⟨Scheme.Hom.resLE_comp_ι g hle⟩ ⟨Scheme.Hom.resLE_comp_ι g (hV.trans hle)⟩ (toModuleHom f)
    rw [Scheme.Modules.pullbackComp_conjugate_id (ι U) (X.homOfLE (le_refl U))
      (Scheme.homOfLE_rfl X U) (X.homOfLE_ι (le_refl U)) (toModuleHom f)] at hcore
    simp only [Category.assoc, Functor.map_comp] at hnat_l hnat_r ⊢
    rw [← reassoc_of% hnat_l, reassoc_of% hnat_r]
    simp only [← Functor.map_comp_assoc]
    rw [reassoc_of% hcore]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
@[simp] lemma pullbackOpenHom_restrictOpenHom {U' : X.Opens} (hU : U' ≤ U) (hle' : V ≤ g ⁻¹ᵁ U')
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom g hle' (restrictOpenHom hU f) =
      pullbackOpenHom g (hle'.trans (Set.preimage_mono hU)) f :=
  hom_ext_of_toModuleHom_eq <| by
  rw [toModuleHom_pullbackOpenHom, toModuleHom_restrictOpenHom, toModuleHom_pullbackOpenHom]
  have hcore := Scheme.Modules.pullbackCompIsoOfCommSq_conjugate_paste g
    (X.homOfLE_ι hU) (X'.homOfLE_ι (le_refl V))
    ⟨by rw [Scheme.homOfLE_rfl, Category.id_comp, Scheme.Hom.resLE_map]⟩
    ⟨Scheme.Hom.resLE_comp_ι g (hle'.trans (Set.preimage_mono hU))⟩
    ⟨Scheme.Hom.resLE_comp_ι g hle'⟩ (toModuleHom f)
  rw [Scheme.Modules.pullbackComp_conjugate_id (ι V) (X'.homOfLE (le_refl V))
    (Scheme.homOfLE_rfl X' V) (X'.homOfLE_ι (le_refl V))] at hcore
  rw [reassoc_of% hcore]

end PullbackHom

/-- Iterated pullback on opens commutes with the comparison for a square of schemes. -/
lemma pullbackOpenHom_pullbackOpenHom_of_commSq {Y Z W : Scheme.{u}}
    {p : Y ⟶ X} {q : W ⟶ Y} {r : Z ⟶ X} {s : W ⟶ Z} (sq : CommSq s q r p)
    {U' : Z.Opens} {V : Y.Opens} {V' : W.Opens}
    (hr : U' ≤ r ⁻¹ᵁ U) (hp : V ≤ p ⁻¹ᵁ U) (hq : V' ≤ q ⁻¹ᵁ V) (hs : V' ≤ s ⁻¹ᵁ U')
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom q hq (pullbackOpenHom p hp f) =
      (pullback (ι V')).map ((pullbackCompIsoOfCommSq sq.flip).hom.app E) ≫
        pullbackOpenHom s hs (pullbackOpenHom r hr f) ≫
        (pullback (ι V')).map ((pullbackCompIsoOfCommSq sq.flip).inv.app F) := by
  let sqV : CommSq (q.resLE V V' hq) (ι V') (ι V) q := ⟨Scheme.Hom.resLE_comp_ι q hq⟩
  let sqS : CommSq (s.resLE U' V' hs) (ι V') (ι U') s := ⟨Scheme.Hom.resLE_comp_ι s hs⟩
  apply hom_ext_of_toModuleHom_eq
  simp only [toModuleHom_pullbackOpenHom, toModuleHom_comp, toModuleHom_map]
  have hL := (Scheme.Modules.pullbackCompIsoOfCommSq sqV).inv.naturality
    (eqToHom (pullback_obj_obj p E))
  have hR := (Scheme.Modules.pullbackCompIsoOfCommSq sqV).hom.naturality
    (eqToHom (pullback_obj_obj p F).symm)
  have hL' := (Scheme.Modules.pullbackCompIsoOfCommSq sqS).inv.naturality
    (eqToHom (pullback_obj_obj r E))
  have hR' := (Scheme.Modules.pullbackCompIsoOfCommSq sqS).hom.naturality
    (eqToHom (pullback_obj_obj r F).symm)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hL hR hL' hR'
  simp only [pullbackCompIsoOfCommSq_hom_app_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hL, reassoc_of% hR, ← reassoc_of% hL', reassoc_of% hR']
  have hcube := pullbackCompIsoOfCommSq_conjugate_cube sq hr hp hq hs (toModuleHom f)
  simp only [Functor.map_comp, Category.assoc] at hcube
  rw [reassoc_of% hcube]
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end OpenHom

end FiniteLocallyFreeSheaf

end TauCeti.AlgebraicGeometry
