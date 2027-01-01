/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom

/-!
# Morphisms of finite locally free sheaves on opens

This file defines restriction of morphisms of finite locally free sheaves to smaller opens
and pullback along scheme morphisms, with computation rules for their interaction, for
equivariant squares, and for opens replaced by isomorphic schemes (`pullbackOpenHom_conj`). It also
defines the tensor product of a morphism on an open with a finite locally free sheaf on the whole
scheme (`FiniteLocallyFreeSheaf.tensorOpenHom`), which is functorial and associative and commutes
with restriction and pullback.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Hom
open Scheme.Opens (ι)

universe u

namespace FiniteLocallyFreeSheaf

section OpenHom

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}

variable {U : X.Opens}

section Restrict

variable {V : X.Opens}

/-- The comparison identifying restriction in two stages with direct restriction. -/
abbrev restrictOpenIso (h : V ≤ U) :
    pullback (ι V) ≅ pullback (ι U) ⋙ pullback (X.homOfLE h) :=
  (pullbackCompIsoOfEq (X.homOfLE_ι h)).symm

/-- Restrict a morphism of finite locally free sheaves from an open `U` to a smaller open `V`. -/
def restrictOpenHom (h : V ≤ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι V)).obj E ⟶ (pullback (ι V)).obj F :=
  let c := restrictOpenIso h
  c.hom.app E ≫ (pullback (X.homOfLE h)).map f ≫ c.inv.app F

/-- Restriction is conjugation of the pullback map by the comparison for a composite. -/
theorem restrictOpenHom_def (h : V ≤ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom h f =
      let c := restrictOpenIso h
      c.hom.app E ≫ (pullback (X.homOfLE h)).map f ≫ c.inv.app F := (rfl)

theorem toModuleHom_restrictOpenHom (h : V ≤ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    toModuleHom (restrictOpenHom h f) =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj E.obj) (X.homOfLE_ι h).symm) ≫
        (Scheme.Modules.pullbackComp (X.homOfLE h) (ι U)).inv.app E.obj ≫
        (Scheme.Modules.pullback (X.homOfLE h)).map (toModuleHom f) ≫
        (Scheme.Modules.pullbackComp (X.homOfLE h) (ι U)).hom.app F.obj ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj F.obj) (X.homOfLE_ι h)) := by
  simp [restrictOpenHom, restrictOpenIso, toModuleHom_def, pullback_map_hom, eqToHom_map,
    pullbackComp_app_hom_hom, pullbackComp_inv_app_hom]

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
    IsIso (restrictOpenHom h f) := by
  unfold restrictOpenHom
  infer_instance

@[simp] lemma restrictOpenHom_inv (h : V ≤ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    restrictOpenHom h (inv f) = inv (restrictOpenHom h f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← restrictOpenHom_comp, IsIso.hom_inv_id, restrictOpenHom_id]

@[simp] lemma restrictOpenHom_map (h : V ≤ U) (f : E ⟶ F) :
    restrictOpenHom h ((pullback (ι U)).map f) = (pullback (ι V)).map f := by
  let c := restrictOpenIso h
  exact NatIso.naturality_2 c f

/-- Restriction to a smaller open preserves the commutative squares whose vertical sides are
restrictions of morphisms on `X`. -/
lemma _root_.CategoryTheory.CommSq.restrictOpenHom (h : V ≤ U) {E' F' : FiniteLocallyFreeSheaf X}
    {m : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F}
    {m' : (pullback (ι U)).obj E' ⟶ (pullback (ι U)).obj F'} {u : E ⟶ E'} {v : F ⟶ F'}
    (sq : CommSq m ((pullback (ι U)).map u) ((pullback (ι U)).map v) m') :
    CommSq (restrictOpenHom h m) ((pullback (ι V)).map u) ((pullback (ι V)).map v)
      (restrictOpenHom h m') :=
  ⟨by simpa only [restrictOpenHom_comp, restrictOpenHom_map] using
    congrArg (FiniteLocallyFreeSheaf.restrictOpenHom h) sq.w⟩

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

/-- The pullback comparison on a restricted square of opens. -/
abbrev _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenIso (hle : V ≤ g ⁻¹ᵁ U) :
    pullback g ⋙ pullback (ι V) ≅ pullback (ι U) ⋙ pullback (g.resLE U V hle) :=
  (pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).symm

/-- Pull back a morphism of finite locally free sheaves on `U ⊆ X` along `g : X' ⟶ X` to an open
`V ⊆ g⁻¹ U`. -/
def _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι V)).obj ((pullback g).obj E) ⟶ (pullback (ι V)).obj ((pullback g).obj F) :=
  let c := pullbackOpenIso g hle
  c.hom.app E ≫ (pullback (g.resLE U V hle)).map f ≫ c.inv.app F

/-- Pullback on opens is conjugation by the comparison for the restriction square. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_def (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom g hle f =
      let c := pullbackOpenIso g hle
      c.hom.app E ≫ (pullback (g.resLE U V hle)).map f ≫ c.inv.app F := (rfl)

theorem _root_.AlgebraicGeometry.Scheme.Hom.toModuleHom_pullbackOpenHom (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    toModuleHom (pullbackOpenHom g hle f) =
      (Scheme.Modules.pullback (ι V)).map (eqToHom (pullback_obj_obj g E)) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).inv.app E.obj ≫
        (Scheme.Modules.pullback (g.resLE U V hle)).map (toModuleHom f) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).hom.app F.obj ≫
        (Scheme.Modules.pullback (ι V)).map (eqToHom (pullback_obj_obj g F).symm) := by
  simp [pullbackOpenHom, pullbackOpenIso, toModuleHom_def, pullback_map_hom, eqToHom_map,
    pullbackCompIsoOfCommSq_inv_app_hom, pullbackCompIsoOfCommSq_hom_app_hom]

@[simp] lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_id
    (hle : V ≤ g ⁻¹ᵁ U) (E : FiniteLocallyFreeSheaf X) :
    pullbackOpenHom g hle (𝟙 ((pullback (ι U)).obj E)) = 𝟙 _ := by simp [pullbackOpenHom]
@[simp] lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_comp
    (hle : V ≤ g ⁻¹ᵁ U) {G : FiniteLocallyFreeSheaf X}
    (f₁ : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    (f₂ : (pullback (ι U)).obj F ⟶ (pullback (ι U)).obj G) :
    pullbackOpenHom g hle (f₁ ≫ f₂) = pullbackOpenHom g hle f₁ ≫ pullbackOpenHom g hle f₂ := by
  simp [pullbackOpenHom]

instance (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    IsIso (pullbackOpenHom g hle f) := by
  unfold pullbackOpenHom
  infer_instance

@[simp] lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_inv (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    pullbackOpenHom g hle (inv f) = inv (pullbackOpenHom g hle f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← pullbackOpenHom_comp, IsIso.hom_inv_id, pullbackOpenHom_id]

@[simp] lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_map
    (hle : V ≤ g ⁻¹ᵁ U) (f : E ⟶ F) :
    pullbackOpenHom g hle ((pullback (ι U)).map f) = (pullback (ι V)).map ((pullback g).map f) := by
  exact NatIso.naturality_2 (pullbackOpenIso g hle) f

/-- Pulling back along equal morphisms gives the same morphism on `V`, up to the identification of
the two pullback functors. -/
@[reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_congr {g g' : X' ⟶ X} (hg : g = g')
    (hle : V ≤ g ⁻¹ᵁ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom g hle f ≫ (pullback (ι V)).map
        ((eqToIso (congrArg (fun g ↦ pullback g) hg)).hom.app F) =
      (pullback (ι V)).map ((eqToIso (congrArg (fun g ↦ pullback g) hg)).hom.app E) ≫
        pullbackOpenHom g' (hle.trans (by rw [hg])) f := by
  subst hg
  simp

/-- Pullback along `g` preserves the commutative squares whose vertical sides are restrictions of
morphisms on `X`. -/
lemma _root_.CategoryTheory.CommSq.pullbackOpenHom (hle : V ≤ g ⁻¹ᵁ U)
    {E' F' : FiniteLocallyFreeSheaf X}
    {m : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F}
    {m' : (pullback (ι U)).obj E' ⟶ (pullback (ι U)).obj F'} {u : E ⟶ E'} {v : F ⟶ F'}
    (sq : CommSq m ((pullback (ι U)).map u) ((pullback (ι U)).map v) m') :
    CommSq (pullbackOpenHom g hle m) ((pullback (ι V)).map ((pullback g).map u))
      ((pullback (ι V)).map ((pullback g).map v)) (pullbackOpenHom g hle m') :=
  ⟨by simpa only [pullbackOpenHom_comp, pullbackOpenHom_map] using
    congrArg (Scheme.Hom.pullbackOpenHom g hle) sq.w⟩

/-- If the restriction of `f : E ⟶ F` to `U` is an isomorphism, then the inverse of the pullback of
its inverse is the restriction to `V` of the pullback of `f`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.inv_pullbackOpenHom_inv_map (hle : V ≤ g ⁻¹ᵁ U)
    (f : E ⟶ F) [IsIso ((pullback (ι U)).map f)] :
    inv (pullbackOpenHom g hle (inv ((pullback (ι U)).map f))) =
      (pullback (ι V)).map ((pullback g).map f) := by
  simp

-- Push the transports from the finite locally free pullback through a second comparison.
private lemma conjugate_toModuleHom_pullbackOpenHom {Z : Scheme.{u}} (k : Z ⟶ (V : Scheme.{u}))
    {G : X'.Modules ⥤ Z.Modules} (c : Scheme.Modules.pullback (ι V) ⋙
      Scheme.Modules.pullback k ≅ G)
    (hle : V ≤ g ⁻¹ᵁ U) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    c.inv.app ((pullback g).obj E).obj ≫
      (Scheme.Modules.pullback k).map (toModuleHom (pullbackOpenHom g hle f)) ≫
      c.hom.app ((pullback g).obj F).obj =
    G.map (eqToHom (pullback_obj_obj g E)) ≫
      c.inv.app ((Scheme.Modules.pullback g).obj E.obj) ≫
      (Scheme.Modules.pullback k).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).inv.app E.obj ≫
          (Scheme.Modules.pullback (g.resLE U V hle)).map (toModuleHom f) ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq ⟨Scheme.Hom.resLE_comp_ι g hle⟩).hom.app F.obj) ≫
      c.hom.app ((Scheme.Modules.pullback g).obj F.obj) ≫
      G.map (eqToHom (pullback_obj_obj g F).symm) := by
  rw [toModuleHom_pullbackOpenHom]
  have hL := c.inv.naturality (eqToHom (pullback_obj_obj g E))
  have hR := c.hom.naturality (eqToHom (pullback_obj_obj g F).symm)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hL hR
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hL, hR]

@[simp] lemma _root_.AlgebraicGeometry.Scheme.Hom.restrictOpenHom_pullbackOpenHom
    {V' : X'.Opens} (hV : V' ≤ V) (hle : V ≤ g ⁻¹ᵁ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom hV (pullbackOpenHom g hle f) = pullbackOpenHom g (hV.trans hle) f :=
  hom_ext_of_toModuleHom_eq <| by
    rw [toModuleHom_restrictOpenHom, toModuleHom_pullbackOpenHom g (hV.trans hle)]
    rw [reassoc_of% (conjugate_toModuleHom_pullbackOpenHom g (X'.homOfLE hV)
      (Scheme.Modules.pullbackComp (X'.homOfLE hV) (ι V)) hle f)]
    have hcore := Scheme.Modules.pullbackCompIsoOfCommSq_conjugate_paste g
      (X.homOfLE_ι (le_refl U)) (X'.homOfLE_ι hV)
      ⟨by rw [Scheme.homOfLE_rfl, Category.comp_id, Scheme.Hom.map_resLE]⟩
      ⟨Scheme.Hom.resLE_comp_ι g hle⟩ ⟨Scheme.Hom.resLE_comp_ι g (hV.trans hle)⟩ (toModuleHom f)
    rw [Scheme.Modules.pullbackComp_conjugate_id (ι U) (X.homOfLE (le_refl U))
      (Scheme.homOfLE_rfl X U) (X.homOfLE_ι (le_refl U)) (toModuleHom f)] at hcore
    rw [reassoc_of% hcore]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
@[simp] lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_restrictOpenHom
    {U' : X.Opens} (hU : U' ≤ U) (hle' : V ≤ g ⁻¹ᵁ U')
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

/-- Pulling a morphism back twice on opens agrees with pullback along the composite. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_comp_base
    {Y Z : Scheme.{u}} (p : Y ⟶ X) (q : Z ⟶ Y)
    {V : Y.Opens} {W : Z.Opens} (hp : V ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ V)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom q hq (pullbackOpenHom p hp f) ≫
        (pullback (ι W)).map ((pullbackComp q p).hom.app F) =
      (pullback (ι W)).map ((pullbackComp q p).hom.app E) ≫
        pullbackOpenHom (q ≫ p) (hq.trans (Set.preimage_mono hp)) f := by
  let a := CommSq.mk (Scheme.Hom.resLE_comp_ι q hq)
  let b := CommSq.mk (Scheme.Hom.resLE_comp_ι p hp)
  let c := (a.flip.vert_comp b.flip).flip
  have hc : pullbackOpenHom (q ≫ p) (hq.trans (Set.preimage_mono hp)) f =
      (pullbackCompIsoOfCommSq c).inv.app E ≫
        (pullback (q.resLE V W hq ≫ p.resLE U V hp)).map f ≫
        (pullbackCompIsoOfCommSq c).hom.app F := by
    have aux (k : (W : Scheme) ⟶ (U : Scheme)) (sq : CommSq k (ι W) (ι U) (q ≫ p))
        (he : k = (q ≫ p).resLE U W (hq.trans (Set.preimage_mono hp))) :
        pullbackOpenHom (q ≫ p) (hq.trans (Set.preimage_mono hp)) f =
          (pullbackCompIsoOfCommSq sq).inv.app E ≫ (pullback k).map f ≫
            (pullbackCompIsoOfCommSq sq).hom.app F := by
      subst k
      exact pullbackOpenHom_def _ _ _
    exact aux _ c (Scheme.Hom.resLE_comp_resLE q hq p hp)
  rw [hc]
  have h (K : FiniteLocallyFreeSheaf X) :
      (pullback (ι W)).map ((pullbackComp q p).hom.app K) ≫
          (pullbackCompIsoOfCommSq c).inv.app K =
        (pullbackCompIsoOfCommSq a).inv.app ((pullback p).obj K) ≫
          (pullback (q.resLE V W hq)).map ((pullbackCompIsoOfCommSq b).inv.app K) ≫
          (pullbackComp (q.resLE V W hq) (p.resLE U V hp)).hom.app ((pullback (ι U)).obj K) := by
    have hh := pullbackCompIsoOfCommSq_vert_comp_hom_app a.flip b.flip K
    rw [← pullbackCompIsoOfCommSq_inv_app_eq_flip a,
      ← pullbackCompIsoOfCommSq_inv_app_eq_flip b] at hh
    rw [pullbackCompIsoOfCommSq_inv_app_eq_flip c]
    exact hh
  have hn := (pullbackComp (q.resLE V W hq) (p.resLE U V hp)).hom.naturality f
  dsimp only [Functor.comp_map] at hn
  rw [← cancel_mono ((pullbackCompIsoOfCommSq c).inv.app F)]
  simp only [pullbackOpenHom_def, Iso.symm_hom, Iso.symm_inv, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app, h, reassoc_of% h E]
  rw [← reassoc_of% hn]
  simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]

/-- Restricting the two equivariant pullbacks to a smaller open and applying the composition
comparison agrees with equivariant pullback along the composite. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.restrictOpenHom_pullbackOpenHom_equivariant_comp
    {X Y Z : Scheme.{u}} (p : Y ⟶ X) {q : Z ⟶ Y} {σ : X ⟶ X} {τ : Y ⟶ Y} {ρ : Z ⟶ Z}
    (sq : CommSq τ p p σ) (sq' : CommSq ρ q q τ)
    {U : X.Opens} {E : FiniteLocallyFreeSheaf X} {V : Y.Opens} {W W' : Z.Opens}
    (hp : V ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ V) (hle : W' ≤ W)
    (f : (FiniteLocallyFreeSheaf.pullback (ι U)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (ι U)).obj ((FiniteLocallyFreeSheaf.pullback σ).obj E)) :
    restrictOpenHom hle
        (pullbackOpenHom q hq
          (pullbackOpenHom p hp f ≫
            (FiniteLocallyFreeSheaf.pullback (ι V)).map ((pullbackCompIsoOfCommSq sq).inv.app E)) ≫
          (FiniteLocallyFreeSheaf.pullback (ι W)).map
            ((pullbackCompIsoOfCommSq sq').inv.app ((FiniteLocallyFreeSheaf.pullback p).obj E))) ≫
      (FiniteLocallyFreeSheaf.pullback (ι W')).map
        ((FiniteLocallyFreeSheaf.pullback ρ).map
          ((FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E)) =
    (FiniteLocallyFreeSheaf.pullback (ι W')).map
        ((FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E) ≫
      pullbackOpenHom (q ≫ p) ((hle.trans hq).trans (Set.preimage_mono hp)) f ≫
      (FiniteLocallyFreeSheaf.pullback (ι W')).map
        ((pullbackCompIsoOfCommSq (sq'.vert_comp sq)).inv.app E) := by
  simp only [pullbackOpenHom_comp, pullbackOpenHom_map, restrictOpenHom_comp,
    restrictOpenHom_map, restrictOpenHom_pullbackOpenHom, Category.assoc]
  have hcomparison := congrArg ((FiniteLocallyFreeSheaf.pullback (ι W')).map)
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_vert_comp_inv_app sq' sq E)
  simp only [Functor.map_comp] at hcomparison
  rw [hcomparison, reassoc_of% (pullbackOpenHom_comp_base p q hp (hle.trans hq) f)]

/-- Pulling an open morphism back along the identity conjugates it by the unit comparison. -/
lemma pullbackOpenHom_id_base (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom (𝟙 X) (V := U) (by simp) f =
      (pullback (ι U)).map ((pullbackId X).hom.app E) ≫ f ≫
        (pullback (ι U)).map ((pullbackId X).inv.app F) := by
  apply hom_ext_of_toModuleHom_eq
  have hle : U ≤ (𝟙 X) ⁻¹ᵁ U := by simp
  have hj : 𝟙 (U : Scheme.{u}) ≫ Scheme.Hom.resLE (𝟙 X) U U hle = 𝟙 _ := by
    rw [← cancel_mono (ι U), Category.id_comp, Scheme.Hom.resLE_comp_ι]
    simp
  have hc := Scheme.Modules.pullbackCompIsoOfCommSq_conjugate_section
    (Category.id_comp (ι U)) hj ⟨Scheme.Hom.resLE_comp_ι (𝟙 X) hle⟩ (toModuleHom f)
  rw [Scheme.Modules.pullbackComp_conjugate_id (ι U) _ rfl (Category.id_comp (ι U))] at hc
  rw [toModuleHom_pullbackOpenHom, reassoc_of% hc]
  simp only [toModuleHom_comp, toModuleHom_map, pullbackId_app_hom_hom, pullbackId_inv_app_hom,
    Functor.map_comp, Category.assoc]

/-- Pulling an open morphism back along the identity to a smaller open is restricting it, up to the
unit comparison. -/
@[reassoc]
lemma pullbackOpenHom_id_comp_pullbackId_hom_app {V : X.Opens} (h : V ≤ U)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    pullbackOpenHom (𝟙 X) (V := V) (by simpa using h) f ≫
        (pullback (ι V)).map ((pullbackId X).hom.app F) =
      (pullback (ι V)).map ((pullbackId X).hom.app E) ≫ restrictOpenHom h f := by
  have hf := congrArg (restrictOpenHom h) (pullbackOpenHom_id_base f)
  simp only [restrictOpenHom_pullbackOpenHom, restrictOpenHom_comp, restrictOpenHom_map] at hf
  rw [hf, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  simp

/-- Iterated pullback on opens commutes with the comparison for a square of schemes. -/
lemma _root_.CategoryTheory.CommSq.pullbackOpenHom_pullbackOpenHom {Y Z W : Scheme.{u}}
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
  simp only [toModuleHom_comp, toModuleHom_map]
  rw [toModuleHom_pullbackOpenHom q hq, toModuleHom_pullbackOpenHom s hs]
  rw [reassoc_of% (conjugate_toModuleHom_pullbackOpenHom p (q.resLE V V' hq)
        (Scheme.Modules.pullbackCompIsoOfCommSq sqV) hp f),
    reassoc_of% (conjugate_toModuleHom_pullbackOpenHom r (s.resLE U' V' hs)
      (Scheme.Modules.pullbackCompIsoOfCommSq sqS) hr f)]
  simp only [pullbackCompIsoOfCommSq_hom_app_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    Functor.map_comp, Category.assoc]
  have hcube := Scheme.Modules.pullbackCompIsoOfCommSq_conjugate_cube sq hr hp hq hs (toModuleHom f)
  simp only [Functor.map_comp, Category.assoc] at hcube
  rw [reassoc_of% hcube]
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end OpenHom

/-- **Pullback of a morphism on an open given on another model.** Let `π` and `π'` compare opens
`O ⊆ P` and `O' ⊆ G⁻¹ O` with schemes `A ⟶ P` and `A' ⟶ P'`, compatibly with `G : P' ⟶ P` and
`q : A' ⟶ A`. If a morphism on `O` corresponds to `φ` on `A`, its pullback along `G` to `O'`
corresponds to the pullback of `φ` along `q`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackOpenHom_conj {P P' A A' : Scheme.{u}}
    {G : P' ⟶ P}
    {O : P.Opens} {O' : P'.Opens} (hle : O' ≤ G ⁻¹ᵁ O) {π : (O : Scheme.{u}) ⟶ A} {i : A ⟶ P}
    {π' : (O' : Scheme.{u}) ⟶ A'} {i' : A' ⟶ P'} {q : A' ⟶ A} (hπ : π ≫ i = O.ι)
    (hπ' : π' ≫ i' = O'.ι) (sq : CommSq (G.resLE O O' hle) π' π q) (sq' : CommSq q i' i G)
    {E F : FiniteLocallyFreeSheaf P}
    (φ : (FiniteLocallyFreeSheaf.pullback i).obj E ⟶ (FiniteLocallyFreeSheaf.pullback i).obj F) :
    Scheme.Hom.pullbackOpenHom G hle ((pullbackCompIsoOfEq hπ).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback π).map φ ≫ (pullbackCompIsoOfEq hπ).hom.app F) =
      (pullbackCompIsoOfEq hπ').inv.app _ ≫
        (FiniteLocallyFreeSheaf.pullback π').map ((pullbackCompIsoOfCommSq sq').inv.app E ≫
          (FiniteLocallyFreeSheaf.pullback q).map φ ≫ (pullbackCompIsoOfCommSq sq').hom.app F) ≫
        (pullbackCompIsoOfEq hπ').hom.app _ := by
  rw [Scheme.Hom.pullbackOpenHom_def]
  exact ((pullbackCompIsoOfCommSq _).app E).inv_comp_eq.mpr
    (pullback_map_conj_comp_pullbackCompIsoOfCommSq_hom_app hπ' hπ sq sq'
      ⟨Scheme.Hom.resLE_comp_ι G hle⟩ φ)

section TensorOpenHom

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {X : Scheme.{u}} {U : X.Opens} {K L : FiniteLocallyFreeSheaf X}
  {E F G : FiniteLocallyFreeSheaf X}

/-- Tensor a morphism `E|_U ⟶ F|_U` of finite locally free sheaves on an open `U` with a finite
locally free sheaf `K` on `X`: the morphism
`(K ⊗ E)|_U ≅ K|_U ⊗ E|_U ⟶ K|_U ⊗ F|_U ≅ (K ⊗ F)|_U`. -/
def tensorOpenHom (K : FiniteLocallyFreeSheaf X)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι U)).obj (K ⊗ E) ⟶ (pullback (ι U)).obj (K ⊗ F) :=
  (pullback (ι U)).tensorObjHom (pullback (ι U)) (𝟙 ((pullback (ι U)).obj K)) f

/-- Tensoring with `K` on `U` is conjugation of the tensor product with `K|_U` by the tensor
comparisons of restriction to `U`. -/
theorem tensorOpenHom_def (K : FiniteLocallyFreeSheaf X)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    tensorOpenHom K f =
      δ (pullback (ι U)) K E ≫ (pullback (ι U)).obj K ◁ f ≫ μ (pullback (ι U)) K F := by
  rw [tensorOpenHom, Functor.tensorObjHom_def, id_tensorHom]

/-- The morphism of modules underlying `tensorOpenHom K f` is the tensor product of `K|_U` with the
one underlying `f`, conjugated by the tensor comparisons of restriction to `U`. -/
theorem toModuleHom_tensorOpenHom (K : FiniteLocallyFreeSheaf X)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    toModuleHom (tensorOpenHom K f) =
      δ (Scheme.Modules.pullback (ι U)) K.obj E.obj ≫
        (Scheme.Modules.pullback (ι U)).obj K.obj ◁ toModuleHom f ≫
          μ (Scheme.Modules.pullback (ι U)) K.obj F.obj := by
  rw [toModuleHom_def, toModuleHom_def, tensorOpenHom_def]
  simp [← id_tensorHom]

@[simp]
lemma tensorOpenHom_id (K E : FiniteLocallyFreeSheaf X) :
    tensorOpenHom K (𝟙 ((pullback (ι U)).obj E)) = 𝟙 _ := by
  rw [tensorOpenHom, Functor.tensorObjHom_id_id]

@[simp]
lemma tensorOpenHom_comp (K : FiniteLocallyFreeSheaf X)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    (g : (pullback (ι U)).obj F ⟶ (pullback (ι U)).obj G) :
    tensorOpenHom K (f ≫ g) = tensorOpenHom K f ≫ tensorOpenHom K g := by
  rw [tensorOpenHom, tensorOpenHom, tensorOpenHom, Functor.tensorObjHom_comp_tensorObjHom,
    Category.comp_id]

/-- Tensoring the restriction of a morphism `f` on `X` is restricting `K ◁ f`. -/
@[simp]
lemma tensorOpenHom_map (K : FiniteLocallyFreeSheaf X) (f : E ⟶ F) :
    tensorOpenHom K ((pullback (ι U)).map f) = (pullback (ι U)).map (K ◁ f) := by
  rw [tensorOpenHom, ← CategoryTheory.Functor.map_id, Functor.tensorObjHom_map_map, id_tensorHom]

instance (K : FiniteLocallyFreeSheaf X) (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F)
    [IsIso f] : IsIso (tensorOpenHom K f) := by
  rw [tensorOpenHom]
  infer_instance

@[simp]
lemma tensorOpenHom_inv (K : FiniteLocallyFreeSheaf X)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) [IsIso f] :
    tensorOpenHom K (inv f) = inv (tensorOpenHom K f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← tensorOpenHom_comp, IsIso.hom_inv_id, tensorOpenHom_id]

/-- Tensor an isomorphism `E|_U ≅ F|_U` on an open with a finite locally free sheaf `K` on `X`. -/
def tensorOpenIso (K : FiniteLocallyFreeSheaf X)
    (e : (pullback (ι U)).obj E ≅ (pullback (ι U)).obj F) :
    (pullback (ι U)).obj (K ⊗ E) ≅ (pullback (ι U)).obj (K ⊗ F) :=
  (pullback (ι U)).tensorObjIso (pullback (ι U)) (Iso.refl _) e

@[simp]
lemma tensorOpenIso_hom (K : FiniteLocallyFreeSheaf X)
    (e : (pullback (ι U)).obj E ≅ (pullback (ι U)).obj F) :
    (tensorOpenIso K e).hom = tensorOpenHom K e.hom := by
  rw [tensorOpenIso, Functor.tensorObjIso_hom, Iso.refl_hom, tensorOpenHom]

@[simp]
lemma tensorOpenIso_inv (K : FiniteLocallyFreeSheaf X)
    (e : (pullback (ι U)).obj E ≅ (pullback (ι U)).obj F) :
    (tensorOpenIso K e).inv = tensorOpenHom K e.inv := by
  rw [tensorOpenIso, Functor.tensorObjIso_inv, Iso.refl_inv, tensorOpenHom]

/-- `tensorOpenHom` is natural in the sheaf one tensors with. -/
@[reassoc]
lemma map_whiskerRight_comp_tensorOpenHom (u : K ⟶ L)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    (pullback (ι U)).map (u ▷ E) ≫ tensorOpenHom L f =
      tensorOpenHom K f ≫ (pullback (ι U)).map (u ▷ F) := by
  rw [tensorOpenHom, tensorOpenHom, ← tensorHom_id, ← tensorHom_id,
    Functor.map_tensorHom_comp_tensorObjHom, Functor.tensorObjHom_comp_map_tensorHom]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Tensoring with `K ⊗ L` is tensoring with `L` and then with `K`, up to the associators. -/
@[reassoc]
lemma tensorOpenHom_tensor (K L : FiniteLocallyFreeSheaf X)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    tensorOpenHom (K ⊗ L) f ≫ (pullback (ι U)).map (α_ K L F).hom =
      (pullback (ι U)).map (α_ K L E).hom ≫ tensorOpenHom K (tensorOpenHom L f) := by
  rw [tensorOpenHom, tensorOpenHom, tensorOpenHom,
    ← Functor.tensorObjHom_tensorObjHom_comp_map_associator, Functor.tensorObjHom_id_id]

/-- Tensoring with the structure sheaf does nothing, up to the left unitors. -/
@[reassoc]
lemma tensorOpenHom_unit (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    tensorOpenHom (𝟙_ (FiniteLocallyFreeSheaf X)) f ≫ (pullback (ι U)).map (λ_ F).hom =
      (pullback (ι U)).map (λ_ E).hom ≫ f := by
  rw [tensorOpenHom, ← Functor.Monoidal.η_ε, Functor.tensorObjHom_η_comp_ε_comp_map_leftUnitor]

/-- Tensoring with a sheaf on `X` commutes with restriction to a smaller open. -/
@[simp]
lemma restrictOpenHom_tensorOpenHom {V : X.Opens} (h : V ≤ U) (K : FiniteLocallyFreeSheaf X)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    restrictOpenHom h (tensorOpenHom K f) = tensorOpenHom K (restrictOpenHom h f) := by
  have hK := restrictOpenHom_id h K
  rw [restrictOpenHom_def] at hK
  dsimp only at hK
  rw [restrictOpenHom_def, restrictOpenHom_def, tensorOpenHom, tensorOpenHom, ← hK,
    Functor.map_tensorObjHom]
  exact Functor.app_comp_tensorObjHom_comp_app _ _ _ _

/-- Tensoring commutes with pullback along `g : X' ⟶ X`, up to the tensor comparisons of `g^*`. -/
@[reassoc]
lemma pullbackOpenHom_tensorOpenHom {X' : Scheme.{u}} (g : X' ⟶ X) {V : X'.Opens}
    (hle : V ≤ g ⁻¹ᵁ U) (K : FiniteLocallyFreeSheaf X)
    (f : (pullback (ι U)).obj E ⟶ (pullback (ι U)).obj F) :
    Scheme.Hom.pullbackOpenHom g hle (tensorOpenHom K f) ≫
        (pullback (ι V)).map (δ (pullback g) K F) =
      (pullback (ι V)).map (δ (pullback g) K E) ≫
        tensorOpenHom ((pullback g).obj K) (Scheme.Hom.pullbackOpenHom g hle f) := by
  have hK := Scheme.Hom.pullbackOpenHom_id g hle K
  rw [Scheme.Hom.pullbackOpenHom_def] at hK
  dsimp only at hK
  rw [Scheme.Hom.pullbackOpenHom_def, Scheme.Hom.pullbackOpenHom_def, tensorOpenHom,
    tensorOpenHom, ← hK, Functor.map_tensorObjHom]
  dsimp only
  rw [Functor.app_comp_tensorObjHom_comp_app, Functor.tensorObjHom_comp_comp, Category.assoc,
    Category.assoc, ← CategoryTheory.Functor.map_comp, Functor.Monoidal.μ_δ,
    (pullback (ι V)).map_id, Category.comp_id]

end TensorOpenHom

end FiniteLocallyFreeSheaf

end TauCeti.AlgebraicGeometry
