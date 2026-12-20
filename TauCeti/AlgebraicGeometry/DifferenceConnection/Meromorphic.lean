/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Sum
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# Meromorphic morphisms of relative difference connections

For a scheme `X`, an endomorphism `σ : X ⟶ X`, and an allowed class `𝒟 : PoleClass σ` of effective
Cartier pole divisors closed under `⊤`, products, and pullback along `σ`, this file constructs:
* the category `RelativeDifferenceConnection.Meromorphic 𝒟` of connections with allowed pole divisor
  and horizontal morphisms defined away from allowed divisors, identified on common enlargements;
* the faithful functor `toMeromorphic 𝒟 I hI` and its compatibility `enlargeToMeromorphicIso`;
* the characterization `Meromorphic.isIso_mkHom_iff` of meromorphic isomorphisms;
* the subsheaf criteria `exists_regularHom_iff_image_range_subset` and
  `exists_regularIso_iff_image_range_eq` for extending meromorphic maps and isomorphisms;
* equivariant pullback `Meromorphic.pullback`, `toMeromorphicPullbackIso`, and arbitrary base
  change `Meromorphic.baseChange` for relative effective Cartier pole divisors.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
* The Stacks Project, *Effective Cartier divisors* (Tag 01WQ).
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Opens (ι)
open Scheme.IdealSheafData (compl_support_mul compl_support_comap comap_mul)

universe u

noncomputable section

section Cube

open Scheme.Modules (pullback pullbackCompIsoOfCommSq)
open Scheme.Hom (resLE_comp_ι)

private lemma pullbackCompIsoOfCommSq_cube_side {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {U Uσ : X.Opens} {V Vσ' : X'.Opens}
    (hUσ : Uσ ≤ σ ⁻¹ᵁ U) (hV : V ≤ h ⁻¹ᵁ U) (hVσ' : Vσ' ≤ σ' ⁻¹ᵁ V) (hVh : Vσ' ≤ h ⁻¹ᵁ Uσ)
    (hfront : h.resLE Uσ Vσ' hVh ≫ σ.resLE U Uσ hUσ = σ'.resLE V Vσ' hVσ' ≫ h.resLE U V hV)
    (K : X.Modules) :
    (pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ' hVσ'⟩).inv.app ((pullback h).obj K) ≫
      (pullback (σ'.resLE V Vσ' hVσ')).map
        ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hV⟩).inv.app K) =
    (pullback (ι Vσ')).map ((pullbackCompIsoOfCommSq ⟨hcomm⟩).inv.app K) ≫
      (pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hVh⟩).inv.app ((pullback σ).obj K) ≫
      (pullback (h.resLE Uσ Vσ' hVh)).map
        ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ hUσ⟩).inv.app K) ≫
      (pullbackCompIsoOfCommSq ⟨hfront⟩).hom.app ((pullback (ι U)).obj K) := by
  let sqU := CommSq.mk (resLE_comp_ι σ hUσ); let sqV := CommSq.mk (resLE_comp_ι σ' hVσ')
  let sqH := CommSq.mk (resLE_comp_ι h hV); let sqHσ := CommSq.mk (resLE_comp_ι h hVh)
  let sqA := CommSq.mk hfront
  have hc := Scheme.Modules.pullbackCompIsoOfCommSq_cube_comm sqU sqV sqH ⟨hcomm⟩ sqA sqHσ K
  rw [← cancel_epi ((pullbackCompIsoOfCommSq sqV).hom.app _),
    ← cancel_mono ((pullbackCompIsoOfCommSq sqA).inv.app _ ≫
      (pullback (h.resLE Uσ Vσ' hVh)).map ((pullbackCompIsoOfCommSq sqU).hom.app K) ≫
      (pullbackCompIsoOfCommSq sqHσ).hom.app ((pullback σ).obj K))]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  exact hc.symm

private lemma pullbackCompIsoOfCommSq_conjugate_cube {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {U Uσ : X.Opens} {V Vσ' : X'.Opens}
    (hUσ : Uσ ≤ σ ⁻¹ᵁ U) (hV : V ≤ h ⁻¹ᵁ U) (hVσ' : Vσ' ≤ σ' ⁻¹ᵁ V) (hVh : Vσ' ≤ h ⁻¹ᵁ Uσ)
    {M N : X.Modules} (φ : (pullback (ι U)).obj M ⟶ (pullback (ι U)).obj N) :
    (pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ' hVσ'⟩).inv.app ((pullback h).obj M) ≫
      (pullback (σ'.resLE V Vσ' hVσ')).map
        ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hV⟩).inv.app M ≫
          (pullback (h.resLE U V hV)).map φ ≫
          (pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hV⟩).hom.app N) ≫
      (pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ' hVσ'⟩).hom.app ((pullback h).obj N) =
    (pullback (ι Vσ')).map ((pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).hom.app M) ≫
      (pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hVh⟩).inv.app ((pullback σ).obj M) ≫
      (pullback (h.resLE Uσ Vσ' hVh)).map
        ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ hUσ⟩).inv.app M ≫
          (pullback (σ.resLE U Uσ hUσ)).map φ ≫
          (pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ hUσ⟩).hom.app N) ≫
      (pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hVh⟩).hom.app ((pullback σ).obj N) ≫
      (pullback (ι Vσ')).map ((pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app N) := by
  have hfront : h.resLE Uσ Vσ' hVh ≫ σ.resLE U Uσ hUσ = σ'.resLE V Vσ' hVσ' ≫ h.resLE U V hV := by
    rw [← cancel_mono (ι U)]; simp [Category.assoc, resLE_comp_ι, hcomm]
  have hside := pullbackCompIsoOfCommSq_cube_side h hcomm hUσ hV hVσ' hVh hfront
  have hside_inv (K : X.Modules) :
      (pullback (σ'.resLE V Vσ' hVσ')).map
          ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hV⟩).hom.app K) ≫
        (pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ' hVσ'⟩).hom.app ((pullback h).obj K) =
      (pullbackCompIsoOfCommSq ⟨hfront⟩).inv.app ((pullback (ι U)).obj K) ≫
        (pullback (h.resLE Uσ Vσ' hVh)).map
          ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ hUσ⟩).hom.app K) ≫
        (pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hVh⟩).hom.app ((pullback σ).obj K) ≫
        (pullback (ι Vσ')).map ((pullbackCompIsoOfCommSq ⟨hcomm⟩).hom.app K) := by
    apply (cancel_epi ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι σ' hVσ'⟩).inv.app _ ≫
      (pullback (σ'.resLE V Vσ' hVσ')).map
        ((pullbackCompIsoOfCommSq ⟨resLE_comp_ι h hV⟩).inv.app K))).1
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
      reassoc_of% (hside K), Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  have hnat := (pullbackCompIsoOfCommSq ⟨hfront⟩).hom.naturality φ
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (hside M), hside_inv N, ← reassoc_of% hnat, Iso.hom_inv_id_app_assoc,
    ← Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip ⟨hcomm⟩ M,
    Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip ⟨hcomm.symm⟩ N]

end Cube

/-! ### Restriction and pullback of morphisms on opens -/

namespace FiniteLocallyFreeSheaf

section OpenHom

variable {X : Scheme.{u}} {U : X.Opens} {E F : FiniteLocallyFreeSheaf X}

/-- View a morphism between pullbacks of finite locally free sheaves to an open `U` as a morphism
of `𝒪_U`-modules. -/
def toModuleHom (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (Scheme.Modules.pullback (ι U)).obj E.obj ⟶ (Scheme.Modules.pullback (ι U)).obj F.obj :=
  eqToHom (pullback_obj_obj (ι U) E).symm ≫ f.hom ≫ eqToHom (pullback_obj_obj (ι U) F)

private lemma openHom_ext {f g : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F}
    (h : toModuleHom f = toModuleHom g) : f = g := ObjectProperty.hom_ext _ <| by
  simpa [toModuleHom] using congrArg (fun k ↦ eqToHom (pullback_obj_obj (ι U) E)
    ≫ k ≫ eqToHom (pullback_obj_obj (ι U) F).symm) h
private lemma toModuleHom_comp {G : FiniteLocallyFreeSheaf X}
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    (g : (pullback (ι U)).obj F ⟶ (pullback (ι U)).obj G) :
    toModuleHom (f ≫ g) = toModuleHom f ≫ toModuleHom g := by simp [toModuleHom]
private lemma toModuleHom_map (f : E ⟶ F) :
    toModuleHom ((pullback (ι U)).map f) = (Scheme.Modules.pullback (ι U)).map f.hom := by
  simp [toModuleHom, pullback_map_hom]

section Restrict

variable {V : X.Opens}

/-- Restrict a morphism of finite locally free sheaves from an open `U` to a smaller open `V`. -/
def restrictOpenHom (h : V ≤ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι V)).obj E ⟶ (pullback (ι V)).obj F :=
  let c := (eqToIso (congrArg (fun k ↦ pullback k) (X.homOfLE_ι h))).symm ≪≫
    (pullbackComp (X.homOfLE h) (ι U)).symm
  c.hom.app E ≫ (pullback (X.homOfLE h)).map f ≫ c.inv.app F

private lemma toModuleHom_restrictOpenHom (h : V ≤ U)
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
    restrictOpenHom le_rfl f = f := openHom_ext <| (toModuleHom_restrictOpenHom le_rfl f).trans <|
  Scheme.Modules.pullbackComp_conjugate_id (ι U) (X.homOfLE le_rfl)
    (Scheme.homOfLE_rfl X U) (X.homOfLE_ι le_rfl) (toModuleHom f)
lemma restrictOpenHom_trans {W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom h₂ (restrictOpenHom h₁ f) = restrictOpenHom (h₂.trans h₁) f := openHom_ext <| by
  rw [toModuleHom_restrictOpenHom, toModuleHom_restrictOpenHom, toModuleHom_restrictOpenHom]
  exact Scheme.Modules.pullbackComp_conjugate_comp (ι U) (ι V) (ι W) (X.homOfLE h₁) (X.homOfLE h₂)
    (X.homOfLE (h₂.trans h₁)) (X.homOfLE_ι h₁) (X.homOfLE_ι h₂) (X.homOfLE_homOfLE h₂ h₁)
    (X.homOfLE_ι (h₂.trans h₁)) (toModuleHom f)
@[simp] lemma restrictOpenHom_id (h : V ≤ U) (E : FiniteLocallyFreeSheaf X) :
    restrictOpenHom h (𝟙 ((pullback (ι U)).obj E)) = 𝟙 _ := by simp [restrictOpenHom]
lemma restrictOpenHom_comp (h : V ≤ U) {G : FiniteLocallyFreeSheaf X}
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    (g : (pullback (ι U)).obj F ⟶ (pullback (ι U)).obj G) :
    restrictOpenHom h (f ≫ g) = restrictOpenHom h f ≫ restrictOpenHom h g := by
  simp [restrictOpenHom]
@[simp] lemma restrictOpenHom_map (h : V ≤ U) (f : E ⟶ F) :
    restrictOpenHom h ((pullback (ι U)).map f) = (pullback (ι V)).map f := by
  simp only [restrictOpenHom]
  have hnat := ((eqToIso (congrArg (fun k ↦ pullback k) (X.homOfLE_ι h))).symm ≪≫
    (pullbackComp (X.homOfLE h) (ι U)).symm).hom.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
lemma restrictOpenHom_injective {K : X.IdealSheafData}
    (h : K.support.compl ≤ U) (hK : K.IsEffectiveCartier) :
    Function.Injective (restrictOpenHom (E := E) (F := F) h) := by
  have := pullback_homOfLE_faithful_of_isEffectiveCartier h hK
  intro f g hfg; simp only [restrictOpenHom, cancel_epi, cancel_mono] at hfg
  exact (pullback (X.homOfLE h)).map_injective hfg

end Restrict

section PullbackHom

variable {X' : Scheme.{u}} (g : X' ⟶ X) {V : X'.Opens}

/-- Pull back a morphism of finite locally free sheaves on `U ⊆ X` along `g : X' ⟶ X` to an open
`V ⊆ g⁻¹ U`. -/
def pullbackOpenHom (hle : V ≤ g ⁻¹ᵁ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι V)).obj ((pullback g).obj E) ⟶ (pullback (ι V)).obj ((pullback g).obj F) :=
  let c := (pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).symm
  c.hom.app E ≫ (pullback (g.resLE U V hle)).map f ≫ c.inv.app F

private lemma toModuleHom_pullbackOpenHom (hle : V ≤ g ⁻¹ᵁ U)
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
lemma pullbackOpenHom_comp (hle : V ≤ g ⁻¹ᵁ U) {G : FiniteLocallyFreeSheaf X}
    (f₁ : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    (f₂ : (pullback (ι U)).obj F ⟶ (pullback (ι U)).obj G) :
    pullbackOpenHom g hle (f₁ ≫ f₂) = pullbackOpenHom g hle f₁ ≫ pullbackOpenHom g hle f₂ := by
  simp [pullbackOpenHom]
@[simp] lemma pullbackOpenHom_map (hle : V ≤ g ⁻¹ᵁ U) (f : E ⟶ F) :
    pullbackOpenHom g hle ((pullback (ι U)).map f) = (pullback (ι V)).map ((pullback g).map f) := by
  simp only [pullbackOpenHom]
  have hnat := (pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).symm.hom.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _
lemma restrictOpenHom_pullbackOpenHom {V' : X'.Opens} (hV : V' ≤ V) (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom hV (pullbackOpenHom g hle f) = pullbackOpenHom g (hV.trans hle) f :=
  openHom_ext <| by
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
lemma pullbackOpenHom_restrictOpenHom {U' : X.Opens} (hU : U' ≤ U) (hle' : V ≤ g ⁻¹ᵁ U')
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom g hle' (restrictOpenHom hU f) =
      pullbackOpenHom g (hle'.trans (Set.preimage_mono hU)) f := openHom_ext <| by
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

/-- Pullback of morphisms on opens commutes with equivariant shifts `h ≫ σ = σ' ≫ h`. -/
lemma pullbackOpenHom_equivariant {X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) {Uσ : X.Opens} {V Vσ' : X'.Opens}
    (hUσ : Uσ ≤ σ ⁻¹ᵁ U) (hV : V ≤ h ⁻¹ᵁ U) (hVσ' : Vσ' ≤ σ' ⁻¹ᵁ V) (hVh : Vσ' ≤ h ⁻¹ᵁ Uσ)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom σ' hVσ' (pullbackOpenHom h hV f) =
      (pullback (ι Vσ')).map ((pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).hom.app E) ≫
        pullbackOpenHom h hVh (pullbackOpenHom σ hUσ f) ≫
        (pullback (ι Vσ')).map ((pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app F) := by
  let sqV : CommSq (σ'.resLE V Vσ' hVσ') (ι Vσ') (ι V) σ' := ⟨Scheme.Hom.resLE_comp_ι σ' hVσ'⟩
  let sqHσ : CommSq (h.resLE Uσ Vσ' hVh) (ι Vσ') (ι Uσ) h := ⟨Scheme.Hom.resLE_comp_ι h hVh⟩
  apply openHom_ext
  rw [toModuleHom_pullbackOpenHom, toModuleHom_pullbackOpenHom, toModuleHom_comp, toModuleHom_comp,
    toModuleHom_map, toModuleHom_map, toModuleHom_pullbackOpenHom, toModuleHom_pullbackOpenHom]
  have hL := (Scheme.Modules.pullbackCompIsoOfCommSq sqV).inv.naturality
    (eqToHom (pullback_obj_obj h E))
  have hR := (Scheme.Modules.pullbackCompIsoOfCommSq sqV).hom.naturality
    (eqToHom (pullback_obj_obj h F).symm)
  have hL' := (Scheme.Modules.pullbackCompIsoOfCommSq sqHσ).inv.naturality
    (eqToHom (pullback_obj_obj σ E))
  have hR' := (Scheme.Modules.pullbackCompIsoOfCommSq sqHσ).hom.naturality
    (eqToHom (pullback_obj_obj σ F).symm)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hL hR hL' hR'
  simp only [pullbackCompIsoOfCommSq_hom_app_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hL, reassoc_of% hR, ← reassoc_of% hL', reassoc_of% hR']
  have hcube := pullbackCompIsoOfCommSq_conjugate_cube h hcomm hUσ hV hVσ' hVh (toModuleHom f)
  simp only [Functor.map_comp, Category.assoc] at hcube
  rw [reassoc_of% hcube]
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end OpenHom

end FiniteLocallyFreeSheaf

open FiniteLocallyFreeSheaf

namespace RelativeDifferenceConnection

/-! ### Allowed classes of pole divisors -/

/-- A class of allowed pole divisors on `(X, σ)`: effective Cartier divisors containing `⊤`,
closed under addition (`I * J`), and closed under pullback along `σ`. -/
@[ext] structure PoleClass {X : Scheme.{u}} (σ : X ⟶ X) where
  /-- Membership predicate on ideal sheaves of `X`. -/
  mem : X.IdealSheafData → Prop
  /-- Every allowed pole divisor is effective Cartier. -/
  isEffectiveCartier : ∀ {I : X.IdealSheafData}, mem I → I.IsEffectiveCartier
  /-- The empty divisor is allowed. -/
  top_mem : mem ⊤
  /-- Sums (products of ideal sheaves) of allowed divisors are allowed. -/
  mul_mem : ∀ {I J : X.IdealSheafData}, mem I → mem J → mem (I * J)
  /-- Pullback along `σ` preserves allowed divisors. -/
  comap_mem : ∀ {I : X.IdealSheafData}, mem I → mem (I.comap σ)

namespace PoleClass

variable {X : Scheme.{u}} {σ : X ⟶ X}

instance : Membership X.IdealSheafData (PoleClass σ) := ⟨fun 𝒟 I ↦ 𝒟.mem I⟩
@[simp] lemma mem_top (𝒟 : PoleClass σ) : (⊤ : X.IdealSheafData) ∈ 𝒟 := 𝒟.top_mem
/-- The class of all effective Cartier divisors on `X`, for a flat endomorphism `σ`. -/
def effectiveCartier (σ : X ⟶ X) [Flat σ] : PoleClass σ where
  mem := Scheme.IdealSheafData.IsEffectiveCartier
  isEffectiveCartier h := h
  top_mem := Scheme.IdealSheafData.isEffectiveCartier_top X
  mul_mem := TauCeti.isEffectiveCartier_mul
  comap_mem hI := hI.comap σ
@[simp] lemma mem_effectiveCartier_iff (σ : X ⟶ X) [Flat σ] {I : X.IdealSheafData} :
    I ∈ effectiveCartier σ ↔ I.IsEffectiveCartier := Iff.rfl
/-- The class of all effective Cartier divisors relative to `S`, for a flat `S`-endomorphism `σ`. -/
def relativeEffectiveCartier {S : Scheme.{u}} (f : X ⟶ S) (σ : X ⟶ X) [Flat σ]
    (hσ : σ ≫ f = f) : PoleClass σ where
  mem I := I.IsRelativeEffectiveCartier f
  isEffectiveCartier h := h.isEffectiveCartier
  top_mem := Scheme.IdealSheafData.isRelativeEffectiveCartier_top f
  mul_mem := TauCeti.isRelativeEffectiveCartier_mul
  comap_mem hI := hσ ▸ hI.comap_of_flat σ
@[simp] lemma mem_relativeEffectiveCartier_iff {S : Scheme.{u}} (f : X ⟶ S) (σ : X ⟶ X) [Flat σ]
    (hσ : σ ≫ f = f) {I : X.IdealSheafData} :
    I ∈ relativeEffectiveCartier f σ hσ ↔ I.IsRelativeEffectiveCartier f := Iff.rfl
private lemma flat_pullback_map_of_flat {B S X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B)
    (σ : X ⟶ X) [Flat σ] (hσ : σ ≫ f = f) :
    Flat (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) := by
  let σS := Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)
  have hpb : IsPullback σS (Limits.pullback.fst f s) (Limits.pullback.fst f s) σ :=
    IsPullback.of_right (by simpa [σS, hσ] using (IsPullback.of_hasPullback f s).flip)
      (by simp [σS]) (IsPullback.of_hasPullback f s).flip
  exact MorphismProperty.of_isPullback hpb.flip inferInstance
/-- Relative effective Cartier pole divisors on a base change `X ×_B S`. -/
def relativeOnPullback {B S X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (σ : X ⟶ X)
    [Flat σ] (hσ : σ ≫ f = f) :
    PoleClass (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) :=
  have := flat_pullback_map_of_flat f s σ hσ
  relativeEffectiveCartier (Limits.pullback.snd f s) _ (by simp)
/-- Arbitrary base change preserves relative effective Cartier pole divisors, with no flatness
hypothesis on `g : S' ⟶ S` or `f : X ⟶ B`. -/
lemma relativeEffectiveCartier_comap_mem {B S S' X : Scheme.{u}}
    (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S) (σ : X ⟶ X) [Flat σ] (hσ : σ ≫ f = f)
    {I : (Limits.pullback f s).IdealSheafData} (hI : I ∈ relativeOnPullback f s σ hσ) :
    I.comap (Limits.pullback.mapSnd f s (g ≫ s) g rfl) ∈ relativeOnPullback f (g ≫ s) σ hσ := by
  have := flat_pullback_map_of_flat f s σ hσ
  have := flat_pullback_map_of_flat f (g ≫ s) σ hσ
  exact hI.comap_of_isPullback (isPullback_mapSnd_snd g s f)

end PoleClass

private lemma enlargeIso_hom_eq_restrictOpenHom {X : Scheme.{u}} (σ : X ⟶ X)
    {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (enlargeIso σ h E).hom = restrictOpenHom h E.iso.hom := by rw [enlargeIso_hom, restrictOpenHom]

private lemma pullbackIso_hom_eq_pullbackOpenHom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    (pullbackIso h hcomm I E).hom = pullbackOpenHom h (I.compl_support_comap h).le E.iso.hom ≫
      (FiniteLocallyFreeSheaf.pullback (ι (I.comap h).support.compl)).map
        ((pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app E.sheaf) := by
  simp only [pullbackIso_hom, pullbackOpenHom, Category.assoc]

/-! ### The meromorphic category -/

/-- An object of the meromorphic category: a relative difference connection with an allowed pole
divisor. -/
structure Meromorphic {X : Scheme.{u}} {σ : X ⟶ X} (𝒟 : PoleClass σ) where
  /-- The allowed pole divisor of the connection. -/
  pole : X.IdealSheafData
  /-- Proof that `pole` belongs to the allowed class `𝒟`. -/
  pole_mem : pole ∈ 𝒟
  /-- The underlying relative difference connection on `(X, σ, pole)`. -/
  conn : RelativeDifferenceConnection σ pole

namespace Meromorphic

section Core

variable {X : Scheme.{u}} {σ : X ⟶ X} {𝒟 : PoleClass σ}

/-- Complement inclusion for `K * σ^* K ⊆ K`. -/
lemma compl_mul_comap_le_left (K : X.IdealSheafData) :
    (K * K.comap σ).support.compl ≤ K.support.compl :=
  (compl_support_mul K (K.comap σ)).le.trans inf_le_left
/-- Complement inclusion for `K * σ^* K ⊆ σ⁻¹ K`. -/
lemma compl_mul_comap_le_preimage (K : X.IdealSheafData) :
    (K * K.comap σ).support.compl ≤ σ ⁻¹ᵁ K.support.compl :=
  ((compl_support_mul K (K.comap σ)).le.trans inf_le_right).trans (K.compl_support_comap σ).le

/-- A representative of a meromorphic horizontal morphism: a morphism on `X ∖ V(bound)` for an
allowed divisor `bound`, intertwining the connections on `X ∖ V(bound * bound.comap σ)`. -/
structure HomRep (E F : Meromorphic 𝒟) where
  /-- An allowed divisor bounding the poles of the morphism. -/
  bound : X.IdealSheafData
  /-- Proof that `bound` belongs to `𝒟`. -/
  bound_mem : bound ∈ 𝒟
  /-- The complement of `bound` lies inside the complement of the source pole divisor. -/
  le_src : bound.support.compl ≤ E.pole.support.compl
  /-- The complement of `bound` lies inside the complement of the target pole divisor. -/
  le_tgt : bound.support.compl ≤ F.pole.support.compl
  /-- The underlying sheaf morphism on `X ∖ V(bound)`. -/
  hom : (FiniteLocallyFreeSheaf.pullback (ι bound.support.compl)).obj E.conn.sheaf ⟶
    (FiniteLocallyFreeSheaf.pullback (ι bound.support.compl)).obj F.conn.sheaf
  /-- Horizontality after restricting to `X ∖ V(bound * bound.comap σ)`. -/
  horizontal :
    restrictOpenHom ((compl_mul_comap_le_left (σ := σ) bound).trans le_src) E.conn.iso.hom ≫
        pullbackOpenHom σ (compl_mul_comap_le_preimage bound) hom =
      restrictOpenHom (compl_mul_comap_le_left (σ := σ) bound) hom ≫
        restrictOpenHom ((compl_mul_comap_le_left (σ := σ) bound).trans le_tgt) F.conn.iso.hom

/-- Restrict a representative to a larger allowed pole divisor. -/
def HomRep.restrict {E F : Meromorphic 𝒟} (r : HomRep E F) {K : X.IdealSheafData} (hK : K ∈ 𝒟)
    (hle : K.support.compl ≤ r.bound.support.compl) : HomRep E F where
  bound := K; bound_mem := hK; le_src := hle.trans r.le_src; le_tgt := hle.trans r.le_tgt
  hom := restrictOpenHom hle r.hom
  horizontal := by
    have hKσ : (K * K.comap σ).support.compl ≤ (r.bound * r.bound.comap σ).support.compl := by
      simp only [compl_support_mul, compl_support_comap]
      exact inf_le_inf hle (Set.preimage_mono hle)
    have h := congrArg (restrictOpenHom hKσ) r.horizontal
    rw [restrictOpenHom_comp, restrictOpenHom_comp] at h
    simpa only [restrictOpenHom_trans, restrictOpenHom_pullbackOpenHom,
      pullbackOpenHom_restrictOpenHom] using h

/-- Two representatives define the same meromorphic morphism when they agree on the complement of
`r₁.bound * r₂.bound`. -/
def HomRep.Rel {E F : Meromorphic 𝒟} (r₁ r₂ : HomRep E F) : Prop :=
  restrictOpenHom ((compl_support_mul r₁.bound r₂.bound).le.trans inf_le_left) r₁.hom =
    restrictOpenHom ((compl_support_mul r₁.bound r₂.bound).le.trans inf_le_right) r₂.hom

lemma HomRep.rel_iff_exists {E F : Meromorphic 𝒟} (r₁ r₂ : HomRep E F) :
    r₁.Rel r₂ ↔ ∃ (K : X.IdealSheafData) (_ : K ∈ 𝒟)
      (h₁ : K.support.compl ≤ r₁.bound.support.compl)
      (h₂ : K.support.compl ≤ r₂.bound.support.compl),
      restrictOpenHom h₁ r₁.hom = restrictOpenHom h₂ r₂.hom := by
  refine ⟨fun h ↦ ⟨r₁.bound * r₂.bound, 𝒟.mul_mem r₁.bound_mem r₂.bound_mem,
    (compl_support_mul _ _).le.trans inf_le_left,
    (compl_support_mul _ _).le.trans inf_le_right, h⟩, ?_⟩
  rintro ⟨K, hK, h₁, h₂, hEq⟩
  let L := K * (r₁.bound * r₂.bound)
  have hLK : L.support.compl ≤ K.support.compl := (compl_support_mul _ _).le.trans inf_le_left
  have hL12 : L.support.compl ≤ (r₁.bound * r₂.bound).support.compl :=
    (compl_support_mul _ _).le.trans inf_le_right
  refine restrictOpenHom_injective hL12
    (𝒟.isEffectiveCartier (𝒟.mul_mem hK (𝒟.mul_mem r₁.bound_mem r₂.bound_mem))) ?_
  rw [restrictOpenHom_trans, restrictOpenHom_trans,
    ← restrictOpenHom_trans h₁ hLK, ← restrictOpenHom_trans h₂ hLK, hEq]

instance HomRep.setoid (E F : Meromorphic 𝒟) : Setoid (HomRep E F) where
  r := HomRep.Rel
  iseqv :=
    { refl := fun r ↦ (HomRep.rel_iff_exists r r).mpr ⟨r.bound, r.bound_mem, le_rfl, le_rfl, rfl⟩
      symm := fun {r₁ r₂} h ↦ by
        obtain ⟨K, hK, h₁, h₂, hEq⟩ := (HomRep.rel_iff_exists r₁ r₂).mp h
        exact (HomRep.rel_iff_exists r₂ r₁).mpr ⟨K, hK, h₂, h₁, hEq.symm⟩
      trans := fun {r₁ r₂ r₃} h₁₂ h₂₃ ↦ by
        obtain ⟨K₁, hK₁, a₁, a₂, e₁⟩ := (HomRep.rel_iff_exists r₁ r₂).mp h₁₂
        obtain ⟨K₂, hK₂, b₂, b₃, e₂⟩ := (HomRep.rel_iff_exists r₂ r₃).mp h₂₃
        have hL1 : (K₁ * K₂).support.compl ≤ K₁.support.compl :=
          (compl_support_mul K₁ K₂).le.trans inf_le_left
        have hL2 : (K₁ * K₂).support.compl ≤ K₂.support.compl :=
          (compl_support_mul K₁ K₂).le.trans inf_le_right
        refine (HomRep.rel_iff_exists r₁ r₃).mpr
          ⟨K₁ * K₂, 𝒟.mul_mem hK₁ hK₂, hL1.trans a₁, hL2.trans b₃, ?_⟩
        rw [← restrictOpenHom_trans a₁ hL1, e₁, restrictOpenHom_trans,
          ← restrictOpenHom_trans b₃ hL2, ← e₂, restrictOpenHom_trans] }

/-- Identity representative on `E.pole`. -/
def HomRep.id (E : Meromorphic 𝒟) : HomRep E E where
  bound := E.pole; bound_mem := E.pole_mem; le_src := le_rfl; le_tgt := le_rfl; hom := 𝟙 _
  horizontal := by rw [pullbackOpenHom_id, restrictOpenHom_id, Category.comp_id, Category.id_comp]

/-- Composite representative on `r₁.bound * r₂.bound`. -/
def HomRep.comp {E F G : Meromorphic 𝒟} (r₁ : HomRep E F) (r₂ : HomRep F G) : HomRep E G where
  bound := r₁.bound * r₂.bound; bound_mem := 𝒟.mul_mem r₁.bound_mem r₂.bound_mem
  le_src := ((compl_support_mul _ _).le.trans inf_le_left).trans r₁.le_src
  le_tgt := ((compl_support_mul _ _).le.trans inf_le_right).trans r₂.le_tgt
  hom := restrictOpenHom ((compl_support_mul _ _).le.trans inf_le_left) r₁.hom ≫
    restrictOpenHom ((compl_support_mul _ _).le.trans inf_le_right) r₂.hom
  horizontal := by
    let K := r₁.bound * r₂.bound
    have h₁ : (K * K.comap σ).support.compl ≤ (r₁.bound * r₁.bound.comap σ).support.compl := by
      simp only [K, compl_support_mul, compl_support_comap]
      exact inf_le_inf inf_le_left (Set.preimage_mono inf_le_left)
    have h₂ : (K * K.comap σ).support.compl ≤ (r₂.bound * r₂.bound.comap σ).support.compl := by
      simp only [K, compl_support_mul, compl_support_comap]
      exact inf_le_inf inf_le_right (Set.preimage_mono inf_le_right)
    have e₁ := congrArg (restrictOpenHom h₁) r₁.horizontal
    have e₂ := congrArg (restrictOpenHom h₂) r₂.horizontal
    rw [restrictOpenHom_comp, restrictOpenHom_comp] at e₁ e₂
    simp only [restrictOpenHom_trans, restrictOpenHom_pullbackOpenHom, pullbackOpenHom_comp,
      restrictOpenHom_comp, pullbackOpenHom_restrictOpenHom] at e₁ e₂ ⊢
    rw [← Category.assoc, e₁, Category.assoc, e₂, Category.assoc]

/-- Composition of representatives respects `HomRep.Rel`. -/
lemma HomRep.Rel.comp {E F G : Meromorphic 𝒟}
    {r₁ s₁ : HomRep E F} {r₂ s₂ : HomRep F G} (h₁ : r₁.Rel s₁) (h₂ : r₂.Rel s₂) :
    (r₁.comp r₂).Rel (s₁.comp s₂) := by
  obtain ⟨K₁, hK₁, a₁, b₁, e₁⟩ := (HomRep.rel_iff_exists r₁ s₁).mp h₁
  obtain ⟨K₂, hK₂, a₂, b₂, e₂⟩ := (HomRep.rel_iff_exists r₂ s₂).mp h₂
  have hL1 : (K₁ * K₂).support.compl ≤ K₁.support.compl :=
    (compl_support_mul K₁ K₂).le.trans inf_le_left
  have hL2 : (K₁ * K₂).support.compl ≤ K₂.support.compl :=
    (compl_support_mul K₁ K₂).le.trans inf_le_right
  have ha : (K₁ * K₂).support.compl ≤ (r₁.bound * r₂.bound).support.compl := by
    simpa only [compl_support_mul] using inf_le_inf a₁ a₂
  have hb : (K₁ * K₂).support.compl ≤ (s₁.bound * s₂.bound).support.compl := by
    simpa only [compl_support_mul] using inf_le_inf b₁ b₂
  refine (HomRep.rel_iff_exists _ _).mpr ⟨K₁ * K₂, 𝒟.mul_mem hK₁ hK₂, ha, hb, ?_⟩
  simp only [HomRep.comp, restrictOpenHom_comp, restrictOpenHom_trans]
  rw [← restrictOpenHom_trans a₁ hL1, e₁, restrictOpenHom_trans,
    ← restrictOpenHom_trans a₂ hL2, e₂, restrictOpenHom_trans]

instance : Category (Meromorphic 𝒟) where
  Hom E F := Quotient (HomRep.setoid E F)
  id E := Quotient.mk _ (HomRep.id E)
  comp := Quotient.lift₂ (fun r₁ r₂ ↦ Quotient.mk _ (r₁.comp r₂)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (h₁.comp h₂)
  id_comp {E F} f := Quotient.inductionOn f fun r ↦ Quotient.sound <| by
    refine (HomRep.rel_iff_exists _ _).mpr ⟨E.pole * r.bound, 𝒟.mul_mem E.pole_mem r.bound_mem,
      le_rfl, (compl_support_mul E.pole r.bound).le.trans inf_le_right, ?_⟩
    simp only [HomRep.comp, HomRep.id, restrictOpenHom_id, Category.id_comp, restrictOpenHom_trans]
  comp_id {E F} f := Quotient.inductionOn f fun r ↦ Quotient.sound <| by
    refine (HomRep.rel_iff_exists _ _).mpr ⟨r.bound * F.pole, 𝒟.mul_mem r.bound_mem F.pole_mem,
      le_rfl, (compl_support_mul r.bound F.pole).le.trans inf_le_left, ?_⟩
    simp only [HomRep.comp, HomRep.id, restrictOpenHom_id, Category.comp_id, restrictOpenHom_trans]
  assoc f g h := Quotient.inductionOn₃ f g h fun r₁ r₂ r₃ ↦ Quotient.sound <| by
    have hle : (r₁.bound * r₂.bound * r₃.bound).support.compl ≤
        (r₁.bound * (r₂.bound * r₃.bound)).support.compl := by
      simp only [compl_support_mul, inf_assoc]; exact le_rfl
    refine (HomRep.rel_iff_exists _ _).mpr ⟨r₁.bound * r₂.bound * r₃.bound,
      𝒟.mul_mem (𝒟.mul_mem r₁.bound_mem r₂.bound_mem) r₃.bound_mem, le_rfl, hle, ?_⟩
    simp only [HomRep.comp, restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_rfl,
      Category.assoc]
/-- Construct a meromorphic morphism from a representative. -/
def mkHom {E F : Meromorphic 𝒟} (r : HomRep E F) : E ⟶ F := Quotient.mk _ r
lemma mkHom_eq_iff {E F : Meromorphic 𝒟} (r₁ r₂ : HomRep E F) :
    mkHom r₁ = mkHom r₂ ↔ r₁.Rel r₂ := Quotient.eq
@[simp] lemma mkHom_restrict {E F : Meromorphic 𝒟} (r : HomRep E F) {K : X.IdealSheafData}
    (hK : K ∈ 𝒟) (hle : K.support.compl ≤ r.bound.support.compl) :
    mkHom (r.restrict hK hle) = mkHom r := (mkHom_eq_iff _ _).mpr <| (HomRep.rel_iff_exists _ _).mpr
  ⟨K, hK, le_rfl, hle, by simp [HomRep.restrict]⟩
lemma id_eq_mkHom (E : Meromorphic 𝒟) : (𝟙 E : E ⟶ E) = mkHom (HomRep.id E) := (rfl)
lemma comp_mkHom {E F G : Meromorphic 𝒟} (r₁ : HomRep E F) (r₂ : HomRep F G) :
    mkHom r₁ ≫ mkHom r₂ = mkHom (r₁.comp r₂) := (rfl)

/-! ### Comparison with regular relative difference connections -/

/-- Forget the fixed pole bound of a regular connection and keep only horizontal maps defined away
from allowed pole divisors. -/
-- Exposed so `toMeromorphic_obj_pole` and `toMeromorphic_obj_conn` reduce in `HomRep` types.
@[expose]
def toMeromorphic (𝒟 : PoleClass σ) (I : X.IdealSheafData) (hI : I ∈ 𝒟) :
    RelativeDifferenceConnection σ I ⥤ Meromorphic 𝒟 where
  obj E := ⟨I, hI, E⟩
  map f := mkHom
    { bound := I, bound_mem := hI, le_src := le_rfl, le_tgt := le_rfl
      hom := (FiniteLocallyFreeSheaf.pullback (ι I.support.compl)).map f.hom.hom
      horizontal := by
        have h := congrArg (restrictOpenHom (compl_mul_comap_le_left (σ := σ) I)) (comm f)
        rw [restrictOpenHom_comp, restrictOpenHom_comp] at h
        simpa only [pullbackOpenHom_map, restrictOpenHom_map] using h }
  map_id E := by simp [id_eq_mkHom, HomRep.id]
  map_comp f g := by
    rw [comp_mkHom, mkHom_eq_iff, HomRep.rel_iff_exists]
    refine ⟨I * I, 𝒟.mul_mem hI hI, (compl_support_mul I I).le.trans inf_le_left, le_rfl, ?_⟩
    dsimp only [HomRep.comp]
    rw [restrictOpenHom_comp, restrictOpenHom_map, restrictOpenHom_map, restrictOpenHom_map,
      restrictOpenHom_map, restrictOpenHom_map, ← Functor.map_comp]
    rfl

@[simp] lemma toMeromorphic_obj_pole (I : X.IdealSheafData) (hI : I ∈ 𝒟)
    (E : RelativeDifferenceConnection σ I) : ((toMeromorphic 𝒟 I hI).obj E).pole = I := (rfl)
@[simp] lemma toMeromorphic_obj_conn (I : X.IdealSheafData) (hI : I ∈ 𝒟)
    (E : RelativeDifferenceConnection σ I) : ((toMeromorphic 𝒟 I hI).obj E).conn = E := (rfl)
instance toMeromorphic_faithful (I : X.IdealSheafData) (hI : I ∈ 𝒟) :
    (toMeromorphic 𝒟 I hI).Faithful where
  map_injective {E F} f g hfg := by
    rw [toMeromorphic, mkHom_eq_iff] at hfg; simp only [HomRep.Rel, restrictOpenHom_map] at hfg
    have hK := 𝒟.isEffectiveCartier (𝒟.mul_mem hI hI)
    have : IsSchemeTheoreticallyDominant (ι (I * I).support.compl) :=
      hK.isSchemeTheoreticallyDominant_support_compl_ι
    have : IsAffineHom (ι (I * I).support.compl) :=
      (I * I).isAffineHom_support_compl_ι_of_locallyPrincipal hK.locallyPrincipal
    exact hom_ext <| (FiniteLocallyFreeSheaf.pullback (ι (I * I).support.compl)).map_injective hfg

/-! ### Meromorphic isomorphisms -/

/-- Inverse representative of a meromorphic morphism whose underlying map on `bound` is an
isomorphism. -/
-- Exposed so `r.inv.bound` and `r.inv.hom` reduce in `exists_regularIso_iff_image_range_eq`.
@[expose]
def HomRep.inv {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] : HomRep F E where
  bound := r.bound; bound_mem := r.bound_mem; le_src := r.le_tgt; le_tgt := r.le_src
  hom := CategoryTheory.inv r.hom
  horizontal := by
    have : IsIso (restrictOpenHom (compl_mul_comap_le_left (σ := σ) r.bound) r.hom) := by
      rw [restrictOpenHom]; infer_instance
    have : IsIso (pullbackOpenHom σ (compl_mul_comap_le_preimage r.bound) r.hom) := by
      rw [pullbackOpenHom]; infer_instance
    have hres : restrictOpenHom (compl_mul_comap_le_left (σ := σ) r.bound)
        (CategoryTheory.inv r.hom) =
        CategoryTheory.inv (restrictOpenHom (compl_mul_comap_le_left (σ := σ) r.bound) r.hom) :=
      IsIso.eq_inv_of_hom_inv_id
        (by rw [← restrictOpenHom_comp, IsIso.hom_inv_id, restrictOpenHom_id])
    have hpb : pullbackOpenHom σ (compl_mul_comap_le_preimage r.bound)
        (CategoryTheory.inv r.hom) =
        CategoryTheory.inv (pullbackOpenHom σ (compl_mul_comap_le_preimage r.bound) r.hom) :=
      IsIso.eq_inv_of_hom_inv_id
        (by rw [← pullbackOpenHom_comp, IsIso.hom_inv_id, pullbackOpenHom_id])
    rw [hres, hpb, ← cancel_epi (restrictOpenHom (compl_mul_comap_le_left (σ := σ) r.bound) r.hom),
      ← cancel_mono (pullbackOpenHom σ (compl_mul_comap_le_preimage r.bound) r.hom)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc]
    exact r.horizontal.symm

/-- Construct an isomorphism in `Meromorphic 𝒟` from a representative that is an isomorphism on
its pole complement. -/
def isoOfRep {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] : E ≅ F where
  hom := mkHom r; inv := mkHom r.inv
  hom_inv_id := by
    rw [comp_mkHom, id_eq_mkHom, mkHom_eq_iff, HomRep.rel_iff_exists]
    have hle : r.bound.support.compl ≤ (r.bound * r.bound).support.compl := by
      simp only [compl_support_mul, inf_idem]; exact le_rfl
    refine ⟨r.bound, r.bound_mem, hle, r.le_src, ?_⟩
    dsimp only [HomRep.comp, HomRep.inv, HomRep.id]
    rw [restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_trans, restrictOpenHom_rfl,
      restrictOpenHom_rfl, IsIso.hom_inv_id, restrictOpenHom_id]
  inv_hom_id := by
    rw [comp_mkHom, id_eq_mkHom, mkHom_eq_iff, HomRep.rel_iff_exists]
    have hle : r.bound.support.compl ≤ (r.bound * r.bound).support.compl := by
      simp only [compl_support_mul, inf_idem]; exact le_rfl
    refine ⟨r.bound, r.bound_mem, hle, r.le_tgt, ?_⟩
    dsimp only [HomRep.comp, HomRep.inv, HomRep.id]
    rw [restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_trans, restrictOpenHom_rfl,
      restrictOpenHom_rfl, IsIso.inv_hom_id, restrictOpenHom_id]
@[simp] lemma isoOfRep_hom {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] :
    (isoOfRep r).hom = mkHom r := (rfl)
@[simp] lemma isoOfRep_inv {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] :
    (isoOfRep r).inv = mkHom r.inv := (rfl)

/-- A meromorphic morphism is an isomorphism exactly when it becomes an isomorphism away from some
allowed divisor (bounding the poles of both the map and its inverse). -/
theorem isIso_mkHom_iff {E F : Meromorphic 𝒟} (r : HomRep E F) :
    IsIso (mkHom r) ↔ ∃ (K : X.IdealSheafData) (_ : K ∈ 𝒟)
      (hK : K.support.compl ≤ r.bound.support.compl), IsIso (restrictOpenHom hK r.hom) := by
  refine ⟨fun _ ↦ ?_, fun ⟨K, hK, hle, hIso⟩ ↦ by
    rw [← mkHom_restrict r hK hle]; have : IsIso (r.restrict hK hle).hom := hIso
    exact (isoOfRep (r.restrict hK hle)).isIso_hom⟩
  obtain ⟨s, hs⟩ := Quotient.exists_rep (CategoryTheory.inv (mkHom r))
  change mkHom s = CategoryTheory.inv (mkHom r) at hs
  obtain ⟨K₁, hK₁, a₁, w₁, e₁⟩ := (HomRep.rel_iff_exists _ _).mp
    ((mkHom_eq_iff _ _).mp (show mkHom (r.comp s) = 𝟙 E by rw [← comp_mkHom, hs, IsIso.hom_inv_id]))
  obtain ⟨K₂, hK₂, a₂, w₂, e₂⟩ := (HomRep.rel_iff_exists _ _).mp
    ((mkHom_eq_iff _ _).mp (show mkHom (s.comp r) = 𝟙 F by rw [← comp_mkHom, hs, IsIso.inv_hom_id]))
  dsimp only [HomRep.comp, HomRep.id] at a₁ w₁ e₁ a₂ w₂ e₂
  have hL1 := (compl_support_mul K₁ K₂).le.trans inf_le_left
  have hL2 := (compl_support_mul K₁ K₂).le.trans inf_le_right
  refine ⟨K₁ * K₂, 𝒟.mul_mem hK₁ hK₂,
    hL1.trans (a₁.trans ((compl_support_mul _ _).le.trans inf_le_left)),
    ⟨restrictOpenHom (hL1.trans (a₁.trans ((compl_support_mul _ _).le.trans inf_le_right))) s.hom,
      ?_, ?_⟩⟩
  · simpa only [restrictOpenHom_trans, restrictOpenHom_comp, restrictOpenHom_id] using
      congrArg (restrictOpenHom hL1) e₁
  · simpa only [restrictOpenHom_trans, restrictOpenHom_comp, restrictOpenHom_id] using
      congrArg (restrictOpenHom hL2) e₂
/-- Enlarging the pole divisor commutes with `toMeromorphic` up to canonical natural
isomorphism. -/
def enlargeToMeromorphicIso {I' I : X.IdealSheafData} (hI : I ∈ 𝒟) (hI' : I' ∈ 𝒟)
    (h : I'.support.compl ≤ I.support.compl) :
    enlarge σ h ⋙ toMeromorphic 𝒟 I' hI' ≅ toMeromorphic 𝒟 I hI := NatIso.ofComponents
  (fun E ↦
    let r : HomRep ⟨I', hI', (enlarge σ h).obj E⟩ ⟨I, hI, E⟩ :=
      { bound := I', bound_mem := hI', le_src := le_rfl, le_tgt := h, hom := 𝟙 _
        horizontal := by
          dsimp only [enlarge, RelativeDifferenceConnection.mk_sheaf]
          rw [pullbackOpenHom_id, restrictOpenHom_id, Category.comp_id, Category.id_comp,
            RelativeDifferenceConnection.mk_iso, enlargeIso_hom_eq_restrictOpenHom,
            restrictOpenHom_trans] }
    @isoOfRep X σ 𝒟 _ _ r (by
      dsimp only [r, enlarge, RelativeDifferenceConnection.mk_sheaf]; exact IsIso.id _))
  (fun f ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, toMeromorphic]
    change mkHom _ ≫ mkHom _ = mkHom _ ≫ mkHom _
    rw [comp_mkHom, comp_mkHom, mkHom_eq_iff, HomRep.rel_iff_exists]
    have hle₁ : I'.support.compl ≤ (I' * I').support.compl := by
      simp only [compl_support_mul, inf_idem]; exact le_rfl
    have hle₂ : I'.support.compl ≤ (I' * I).support.compl := by
      simp only [compl_support_mul, le_inf_iff]; exact ⟨le_rfl, h⟩
    refine ⟨I', hI', hle₁, hle₂, ?_⟩
    dsimp only [HomRep.comp, enlarge, RelativeDifferenceConnection.mk_sheaf]
    simp only [restrictOpenHom_id, Category.comp_id, Category.id_comp, restrictOpenHom_map]; rfl)

/-! ### Subsheaf criteria for regular extensions and isomorphisms -/

/-- For a quasi-compact scheme-theoretically dominant morphism `j : U ⟶ X`, the unit of
`j^* ⊣ j_*` on any finite locally free `𝒪_X`-module is a monomorphism. -/
lemma mono_pullbackPushforwardAdjunction_unit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] {M : X.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree X M) :
    Mono ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M) where
  right_cancellation _ _ hfg := Scheme.Modules.hom_ext_of_pullback_map_eq j hM <| by
    have htri : (Scheme.Modules.pullback j).map
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction j).counit.app
          ((Scheme.Modules.pullback j).obj M) = 𝟙 _ :=
      (Scheme.Modules.pullbackPushforwardAdjunction j).left_triangle_components M
    simpa only [Functor.map_comp, Category.assoc, htri, Category.comp_id] using
      congrArg (fun k ↦ (Scheme.Modules.pullback j).map k ≫
        (Scheme.Modules.pullbackPushforwardAdjunction j).counit.app _) hfg

private lemma exists_comp_eq_iff_range_subset {M N P : X.Modules}
    (i : N ⟶ P) [Mono i] (g : M ⟶ P) :
    (∃ f : M ⟶ N, f ≫ i = g) ↔ ∀ W : X.Opens, Set.range (g.app W) ⊆ Set.range (i.app W) := by
  have : Mono ((Scheme.Modules.toPresheafOfModules X).map i) := inferInstance
  have hinj (W : X.Opensᵒᵖ) : Function.Injective (i.val.app W) :=
    _root_.PresheafOfModules.injective_of_mono ((Scheme.Modules.toPresheafOfModules X).map i) W
  refine ⟨fun ⟨f, hf⟩ W _ ⟨m, hm⟩ ↦ ⟨f.app W m, by simpa [← hf] using hm⟩, fun hsub ↦ ?_⟩
  have hk_ex (W : X.Opensᵒᵖ) (m : M.val.obj W) : ∃ n : N.val.obj W, i.val.app W n = g.val.app W m :=
    hsub W.unop ⟨m, rfl⟩
  choose k hk using hk_ex
  let f : M ⟶ N :=
    { val :=
        { app W := ModuleCat.ofHom
            { toFun := k W
              map_add' := fun m₁ m₂ ↦ hinj W <| by rw [hk, map_add, map_add, hk, hk]
              map_smul' := fun r m ↦ hinj W <| by
                rw [RingHom.id_apply, hk, map_smul, map_smul, hk] }
          naturality := fun {W₁ W₂} α ↦ by
            ext m; apply hinj W₂
            have hn₁ := congrArg (fun φ ↦ φ (k W₁ m)) (i.val.naturality α)
            have hn₂ := congrArg (fun φ ↦ φ m) (g.val.naturality α)
            dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
              LinearMap.coe_mk, AddHom.coe_mk] at hn₁ hn₂ ⊢
            exact (hk W₂ _).trans (hn₂.trans ((congrArg _ (hk W₁ m).symm).trans hn₁.symm)) } }
  exact ⟨f, Scheme.Modules.hom_ext _ _ fun W ↦ by ext m; exact hk (.op W) m⟩

/-- A meromorphic morphism between regular connections extends to a regular morphism iff on every
open it carries sections of the source sheaf into sections of the target sheaf. -/
theorem exists_regularHom_iff_image_range_subset {I : X.IdealSheafData} (hI : I ∈ 𝒟)
    {E F : RelativeDifferenceConnection σ I}
    (r : HomRep ((toMeromorphic 𝒟 I hI).obj E) ((toMeromorphic 𝒟 I hI).obj F)) :
    let j := ι r.bound.support.compl
    let uE := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app E.sheaf.obj
    let uF := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F.sheaf.obj
    (∃ f : E ⟶ F, (toMeromorphic 𝒟 I hI).map f = mkHom r) ↔ ∀ W : X.Opens,
      ((Scheme.Modules.pushforward j).map (toModuleHom r.hom)).app W '' Set.range (uE.app W) ⊆
        Set.range (uF.app W) := by
  intro j uE uF
  have : IsSchemeTheoreticallyDominant j :=
    (𝒟.isEffectiveCartier r.bound_mem).isSchemeTheoreticallyDominant_support_compl_ι
  have : IsAffineHom j := r.bound.isAffineHom_support_compl_ι_of_locallyPrincipal
    (𝒟.isEffectiveCartier r.bound_mem).locallyPrincipal
  have : Mono uF := mono_pullbackPushforwardAdjunction_unit j F.sheaf.property
  let g : E.sheaf.obj ⟶ (Scheme.Modules.pullback j ⋙ Scheme.Modules.pushforward j).obj
      F.sheaf.obj := uE ≫ (Scheme.Modules.pushforward j).map (toModuleHom r.hom)
  trans (∃ f₀ : E.sheaf.obj ⟶ F.sheaf.obj, f₀ ≫ uF = g)
  swap
  · exact (exists_comp_eq_iff_range_subset uF g).trans <| forall_congr' fun W ↦ by
      dsimp only [g, toMeromorphic]; rw [← Set.range_comp]; rfl
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f₀, hf₀⟩ ↦ ?_⟩
  · obtain ⟨K, hK, _, h₂, hEq⟩ := (HomRep.rel_iff_exists _ _).mp ((mkHom_eq_iff _ _).mp hf)
    have heq : (FiniteLocallyFreeSheaf.pullback j).map f.hom.hom = r.hom :=
      restrictOpenHom_injective h₂ (𝒟.isEffectiveCartier hK)
        (by rw [restrictOpenHom_map]; simpa only [restrictOpenHom_map] using hEq)
    refine ⟨f.hom.hom.hom, ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.naturality
      f.hom.hom.hom).trans (congrArg (uE ≫ (Scheme.Modules.pushforward j).map ·)
        ((toModuleHom_map f.hom.hom).symm.trans (congrArg toModuleHom heq)))⟩
  · let adj := Scheme.Modules.pullbackPushforwardAdjunction j
    let f₁ : E.sheaf ⟶ F.sheaf := ObjectProperty.homMk f₀
    have hmap : (FiniteLocallyFreeSheaf.pullback j).map f₁ = r.hom :=
      openHom_ext <| (toModuleHom_map f₁).trans <|
        (adj.homEquiv E.sheaf.obj ((Scheme.Modules.pullback j).obj F.sheaf.obj)).injective <| by
          have h := hf₀; dsimp only [g, uE, uF, toMeromorphic] at h
          rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
          exact (adj.unit.naturality f₀).symm.trans h
    have hle : (r.bound * r.bound.comap σ).support.compl ≤ I.support.compl :=
      (compl_mul_comap_le_left (σ := σ) r.bound).trans r.le_src
    have := pullback_homOfLE_faithful_of_isEffectiveCartier hle
      (𝒟.isEffectiveCartier (𝒟.mul_mem r.bound_mem (𝒟.comap_mem r.bound_mem)))
    have hhor := (FiniteLocallyFreeSheaf.pullback (X.homOfLE hle)).map_injective <|
      (enlarge_comm_iff σ hle f₁).mp <| by
        rw [enlargeIso_hom_eq_restrictOpenHom, enlargeIso_hom_eq_restrictOpenHom]
        have hr := r.horizontal; dsimp only [toMeromorphic] at hr
        rw [← hmap, pullbackOpenHom_map, restrictOpenHom_map] at hr; exact hr
    exact ⟨homMk f₁ hhor, (mkHom_eq_iff _ _).mpr <| (HomRep.rel_iff_exists _ _).mpr
      ⟨r.bound, r.bound_mem, show r.bound.support.compl ≤ I.support.compl from r.le_src, le_rfl,
        by dsimp only; rw [restrictOpenHom_map, restrictOpenHom_rfl]; exact hmap⟩⟩

/-- An invertible meromorphic morphism extends to a regular isomorphism iff on every open it maps
sections of the source sheaf onto sections of the target sheaf. -/
theorem exists_regularIso_iff_image_range_eq {I : X.IdealSheafData} (hI : I ∈ 𝒟)
    {E F : RelativeDifferenceConnection σ I}
    (r : HomRep ((toMeromorphic 𝒟 I hI).obj E) ((toMeromorphic 𝒟 I hI).obj F)) [IsIso r.hom] :
    let j := ι r.bound.support.compl
    let uE := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app E.sheaf.obj
    let uF := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F.sheaf.obj
    (∃ e : E ≅ F, (toMeromorphic 𝒟 I hI).mapIso e = isoOfRep r) ↔ ∀ W : X.Opens,
      ((Scheme.Modules.pushforward j).map (toModuleHom r.hom)).app W '' Set.range (uE.app W) =
        Set.range (uF.app W) := by
  intro j uE uF
  dsimp only [toMeromorphic, Functor.comp_obj, Functor.id_obj]
  have hcancel {M N : X.Modules}
      (φ : (Scheme.Modules.pullback j).obj M ⟶ (Scheme.Modules.pullback j).obj N)
      (ψ : (Scheme.Modules.pullback j).obj N ⟶ (Scheme.Modules.pullback j).obj M)
      (h : φ ≫ ψ = 𝟙 _) (W : X.Opens) (x) :
      ((Scheme.Modules.pushforward j).map ψ).app W
        (((Scheme.Modules.pushforward j).map φ).app W x) = x := by
    have := congrArg (fun k ↦ ((Scheme.Modules.pushforward j).map k).app W x) h
    rwa [Functor.map_comp, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      (Scheme.Modules.pushforward j).map_id, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply] at this
  have hinv_hom : toModuleHom (CategoryTheory.inv r.hom) ≫ toModuleHom r.hom = 𝟙 _ :=
    (toModuleHom_comp (CategoryTheory.inv r.hom) r.hom).symm.trans
      (by simp [toModuleHom, IsIso.inv_hom_id])
  have hhom_inv : toModuleHom r.hom ≫ toModuleHom (CategoryTheory.inv r.hom) = 𝟙 _ :=
    (toModuleHom_comp r.hom (CategoryTheory.inv r.hom)).symm.trans
      (by simp [toModuleHom, IsIso.hom_inv_id])
  have hinv_iff : (∃ g : F ⟶ E, (toMeromorphic 𝒟 I hI).map g = mkHom r.inv) ↔
      ∀ W : X.Opens, ((Scheme.Modules.pushforward j).map
        (toModuleHom (CategoryTheory.inv r.hom))).app W '' Set.range (uF.app W) ⊆
          Set.range (uE.app W) := exists_regularHom_iff_image_range_subset hI r.inv
  refine ⟨fun ⟨e, he⟩ W ↦ Set.Subset.antisymm
    ((exists_regularHom_iff_image_range_subset hI r).mp ⟨e.hom, congrArg Iso.hom he⟩ W)
    (fun y hy ↦ by
      obtain ⟨z, hz⟩ := hinv_iff.mp ⟨e.inv, congrArg Iso.inv he⟩ W (Set.mem_image_of_mem _ hy)
      exact ⟨uE.app W z, ⟨z, rfl⟩, hz.symm ▸ hcancel _ _ hinv_hom W y⟩), fun heq ↦ ?_⟩
  obtain ⟨f, hf⟩ := (exists_regularHom_iff_image_range_subset hI r).mpr fun W ↦ (heq W).subset
  obtain ⟨g, hg⟩ := hinv_iff.mpr <| by
    rintro W _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := (heq W).symm.subset hy
    exact ⟨x, (hcancel _ _ hhom_inv W (uE.app W x)).symm⟩
  refine ⟨⟨f, g, ?_, ?_⟩, Iso.ext hf⟩ <;> apply (toMeromorphic 𝒟 I hI).map_injective <;>
    simp [Functor.map_comp, hf, hg, ← isoOfRep_hom, ← isoOfRep_inv]

end Core

/-! ### Equivariant pullback and base change -/

section Pullback

variable {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
  {𝒟 : PoleClass σ} {𝒟' : PoleClass σ'}

/-- Pull back a representative of a meromorphic horizontal morphism along an equivariant map
`h : X' ⟶ X` preserving allowed pole divisors. -/
def HomRep.pullback (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    {E F : Meromorphic 𝒟} (r : HomRep E F) :
    HomRep
      (⟨E.pole.comap h, h𝒟 E.pole_mem,
        (RelativeDifferenceConnection.pullback h hcomm E.pole).obj E.conn⟩ : Meromorphic 𝒟')
      ⟨F.pole.comap h, h𝒟 F.pole_mem,
        (RelativeDifferenceConnection.pullback h hcomm F.pole).obj F.conn⟩ where
  bound := r.bound.comap h; bound_mem := h𝒟 r.bound_mem
  le_src := Scheme.IdealSheafData.compl_support_comap_mono r.le_src h
  le_tgt := Scheme.IdealSheafData.compl_support_comap_mono r.le_tgt h
  hom := pullbackOpenHom h (r.bound.compl_support_comap h).le r.hom
  horizontal := by
    have hle : (r.bound.comap h * (r.bound.comap h).comap σ').support.compl ≤
        h ⁻¹ᵁ (r.bound * r.bound.comap σ).support.compl := by
      simp only [compl_support_mul, compl_support_comap, ← Scheme.Hom.comp_preimage, ← hcomm]
      exact le_rfl
    have hpb := congrArg (pullbackOpenHom h hle) r.horizontal
    rw [pullbackOpenHom_comp, pullbackOpenHom_comp] at hpb
    have heq := pullbackOpenHom_equivariant h hcomm (compl_mul_comap_le_preimage r.bound)
      (r.bound.compl_support_comap h).le (compl_mul_comap_le_preimage _) hle r.hom
    dsimp only [RelativeDifferenceConnection.pullback, RelativeDifferenceConnection.mk_sheaf]
    rw [heq]
    have hpb' := congrArg
      (· ≫ (FiniteLocallyFreeSheaf.pullback _).map
        ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app F.conn.sheaf)) hpb
    simpa only [RelativeDifferenceConnection.mk_iso,
      pullbackIso_hom_eq_pullbackOpenHom h hcomm E.pole E.conn,
      pullbackIso_hom_eq_pullbackOpenHom h hcomm F.pole F.conn, restrictOpenHom_comp,
      restrictOpenHom_pullbackOpenHom, pullbackOpenHom_restrictOpenHom, restrictOpenHom_map,
      Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.id_comp] using hpb'

/-- Equivariant pullback of meromorphic relative difference connections along `h : X' ⟶ X`
preserving allowed pole divisors. -/
-- Exposed so `toMeromorphicPullbackIso` identifies the object projections definitionally.
@[expose]
def pullback (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟') :
    Meromorphic 𝒟 ⥤ Meromorphic 𝒟' where
  obj E := ⟨E.pole.comap h, h𝒟 E.pole_mem,
    (RelativeDifferenceConnection.pullback h hcomm E.pole).obj E.conn⟩
  map f := Quotient.liftOn f (fun r ↦ mkHom (r.pullback h hcomm h𝒟)) fun r₁ r₂ hrel ↦ by
    obtain ⟨K, hK, h₁, h₂, hEq⟩ := (HomRep.rel_iff_exists r₁ r₂).mp hrel
    refine (mkHom_eq_iff _ _).mpr <| (HomRep.rel_iff_exists _ _).mpr
      ⟨K.comap h, h𝒟 hK, Scheme.IdealSheafData.compl_support_comap_mono h₁ h,
        Scheme.IdealSheafData.compl_support_comap_mono h₂ h, ?_⟩
    dsimp only [HomRep.pullback, RelativeDifferenceConnection.pullback,
      RelativeDifferenceConnection.mk_sheaf]
    rw [restrictOpenHom_pullbackOpenHom, restrictOpenHom_pullbackOpenHom,
      ← pullbackOpenHom_restrictOpenHom h h₁ (K.compl_support_comap h).le, hEq,
      pullbackOpenHom_restrictOpenHom]
  map_id E := by
    rw [id_eq_mkHom]; change mkHom _ = mkHom _
    rw [mkHom_eq_iff, HomRep.rel_iff_exists]
    refine ⟨E.pole.comap h, h𝒟 E.pole_mem, le_rfl, le_rfl, ?_⟩
    dsimp only [HomRep.id, HomRep.pullback, RelativeDifferenceConnection.pullback,
      RelativeDifferenceConnection.mk_sheaf]
    rw [restrictOpenHom_rfl, restrictOpenHom_rfl, pullbackOpenHom_id]
  map_comp f g := Quotient.inductionOn₂ f g fun r₁ r₂ ↦ by
    change mkHom _ = mkHom _ ≫ mkHom _
    rw [comp_mkHom, mkHom_eq_iff, HomRep.rel_iff_exists]
    have hle : (r₁.bound.comap h * r₂.bound.comap h).support.compl ≤
        ((r₁.bound * r₂.bound).comap h).support.compl := by simp [comap_mul]
    refine ⟨r₁.bound.comap h * r₂.bound.comap h, 𝒟'.mul_mem (h𝒟 r₁.bound_mem) (h𝒟 r₂.bound_mem),
      hle, le_rfl, ?_⟩
    dsimp only [HomRep.comp, HomRep.pullback, RelativeDifferenceConnection.pullback,
      RelativeDifferenceConnection.mk_sheaf]
    rw [restrictOpenHom_rfl, restrictOpenHom_pullbackOpenHom, pullbackOpenHom_comp,
      pullbackOpenHom_restrictOpenHom, pullbackOpenHom_restrictOpenHom,
      restrictOpenHom_pullbackOpenHom, restrictOpenHom_pullbackOpenHom]

/-- `toMeromorphic` commutes with equivariant pullback up to canonical natural isomorphism. -/
def toMeromorphicPullbackIso (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    (I : X.IdealSheafData) (hI : I ∈ 𝒟) :
    RelativeDifferenceConnection.pullback h hcomm I ⋙ toMeromorphic 𝒟' (I.comap h) (h𝒟 hI) ≅
      toMeromorphic 𝒟 I hI ⋙ pullback h hcomm h𝒟 :=
  NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun f ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, eqToIso_refl, Iso.refl_hom,
      toMeromorphic, pullback]
    change mkHom _ ≫ 𝟙 _ = 𝟙 _ ≫ mkHom _
    rw [Category.comp_id, Category.id_comp, mkHom_eq_iff, HomRep.rel_iff_exists]
    refine ⟨I.comap h, h𝒟 hI, le_rfl, le_rfl, ?_⟩
    dsimp only [HomRep.pullback, RelativeDifferenceConnection.pullback,
      RelativeDifferenceConnection.mk_sheaf]
    rw [restrictOpenHom_rfl, restrictOpenHom_rfl, pullbackOpenHom_map]; rfl

/-- Base change of meromorphic relative difference connections along an arbitrary morphism of
bases `g : S' ⟶ S` for relative effective Cartier pole divisors. -/
abbrev baseChange {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) [Flat σ] (hσ : σ ≫ f = f) :
    Meromorphic (PoleClass.relativeOnPullback f s σ hσ) ⥤
      Meromorphic (PoleClass.relativeOnPullback f (g ≫ s) σ hσ) :=
  pullback (Limits.pullback.mapSnd f s (g ≫ s) g rfl) (by ext <;> simp)
    (PoleClass.relativeEffectiveCartier_comap_mem f s g σ hσ)

end Pullback

end Meromorphic

end RelativeDifferenceConnection

end

end TauCeti.AlgebraicGeometry
