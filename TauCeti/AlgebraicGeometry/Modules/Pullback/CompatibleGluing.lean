/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Compatibility of module gluings with pullback

The canonical pullback comparison gives compatible gluing data for any module on the base.
The predicate `CommSq.IsCompatibleGluing` records this agreement with a chosen gluing map.
This compatibility transports along isomorphisms of base modules. The comparison between two
pullback isomorphisms also commutes after taking inverses and restricting to an open.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- An isomorphism `L_X ≅ f^* L` and `L_Y ≅ g^* L` is compatible with a gluing isomorphism
`φ : i^* L_X ≅ j^* L_Y` around a commutative square `i ≫ f = j ≫ g`. -/
def _root_.CategoryTheory.CommSq.IsCompatibleGluing (sq : CommSq i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules} (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    (L : Z.Modules) (eX : L_X ≅ (pullback f).obj L) (eY : L_Y ≅ (pullback g).obj L) : Prop :=
  (pullback i).map eX.hom ≫ (pullbackCompIsoOfCommSq sq).hom.app L =
    φ.hom ≫ (pullback j).map eY.hom

theorem _root_.CategoryTheory.CommSq.isCompatibleGluing_iff (sq : CommSq i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules} (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    (L : Z.Modules) (eX : L_X ≅ (pullback f).obj L) (eY : L_Y ≅ (pullback g).obj L) :
    sq.IsCompatibleGluing φ L eX eY ↔
      (pullback i).map eX.hom ≫ (pullbackCompIsoOfCommSq sq).hom.app L =
        φ.hom ≫ (pullback j).map eY.hom := Iff.rfl

/-- The two pullbacks of a module are compatible with the canonical comparison on a square. -/
@[simp] theorem _root_.CategoryTheory.CommSq.isCompatibleGluing_refl (h : CommSq i j f g)
    (L : Z.Modules) :
    h.IsCompatibleGluing ((pullbackCompIsoOfCommSq h).app L) L (Iso.refl _) (Iso.refl _) := by
  rw [CommSq.isCompatibleGluing_iff]
  simp

/-- Transport compatibility with a fixed gluing isomorphism along an isomorphism of modules. -/
theorem _root_.CategoryTheory.CommSq.IsCompatibleGluing.of_iso {h : CommSq i j f g}
    {L_X : X.Modules} {L_Y : Y.Modules} {φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y}
    {L L' : Z.Modules} {eX : L_X ≅ (pullback f).obj L} {eY : L_Y ≅ (pullback g).obj L}
    (hc : h.IsCompatibleGluing φ L eX eY) (e : L ≅ L') :
    h.IsCompatibleGluing φ L' (eX ≪≫ (pullback f).mapIso e) (eY ≪≫ (pullback g).mapIso e) := by
  rw [CommSq.isCompatibleGluing_iff] at hc ⊢
  have hn := (pullbackCompIsoOfCommSq h).hom.naturality e.hom
  simp only [Functor.comp_map] at hn
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [hn, reassoc_of% hc]

/-- The comparisons between two compatible gluings commute over the common pullback. -/
theorem _root_.CategoryTheory.CommSq.IsCompatibleGluing.comparison_comm (h : CommSq i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules}
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : h.IsCompatibleGluing φ L₁ eX₁ eY₁)
    (h₂ : h.IsCompatibleGluing φ L₂ eX₂ eY₂) :
    (pullback i).map (eX₁.symm ≪≫ eX₂).hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map (eY₁.symm ≪≫ eY₂).hom := by
  rw [CommSq.isCompatibleGluing_iff] at h₁ h₂
  have sq₁ := CommSq.horiz_inv (f := (pullback i).mapIso eX₁)
    (i := (pullback j).mapIso eY₁) (g := φ.hom)
    (h := (pullbackCompIsoOfCommSq h).hom.app L₁) ⟨h₁⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
  exact (sq₁.horiz_comp (CommSq.mk h₂)).w

/-- If `αX` and `αY` commute with the pullback comparison on `W`, their inverses,
transported to the restrictions over `V`, commute with the restricted pullback comparison. -/
theorem pullbackCompIsoOfCommSq_restrict_hom_comm
    (h : CommSq i j f g) {L₁ L₂ : Z.Modules}
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h).hom.app L₂ =
      (pullbackCompIsoOfCommSq h).hom.app L₁ ≫ (pullback j).map αY.hom)
    (V : Z.Opens) :
    (pullback (i ∣_ f ⁻¹ᵁ V)).map
        ((pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f V))).hom.app L₂ ≫
      (pullback (f ⁻¹ᵁ V).ι).map αX.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f V))).inv.app L₁) ≫
        (pullbackCompIsoOfCommSq (h.restrict V)).hom.app ((pullback V.ι).obj L₁) =
      (pullbackCompIsoOfCommSq (h.restrict V)).hom.app ((pullback V.ι).obj L₂) ≫
        (pullback (j.resLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ f ⁻¹ᵁ V)
          (h.preimage_preimage_eq V).le)).map
        ((pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g V))).hom.app L₂ ≫
      (pullback (g ⁻¹ᵁ V).ι).map αY.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g V))).inv.app L₁) := by
  let jU := j.resLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ f ⁻¹ᵁ V) (h.preimage_preimage_eq V).le
  let sqF := CommSq.mk (morphismRestrict_ι f V).symm
  let sqG := CommSq.mk (morphismRestrict_ι g V).symm
  let sqI := CommSq.mk (morphismRestrict_ι i (f ⁻¹ᵁ V)).symm
  let sqJ := CommSq.mk (Scheme.Hom.resLE_comp_ι j (h.preimage_preimage_eq V).le).symm
  have hαinv : (pullback i).map αX.inv ≫ (pullbackCompIsoOfCommSq h).hom.app L₁ =
      (pullbackCompIsoOfCommSq h).hom.app L₂ ≫ (pullback j).map αY.inv := by
    exact (CommSq.horiz_inv (f := (pullback i).mapIso αX)
      (i := (pullback j).mapIso αY) ⟨hα⟩).w
  -- Compare the two paths around the restriction cube for each module.
  have hc₁ := pullbackCompIsoOfCommSq_cube_comm h (h.restrict V)
    sqF sqG sqI sqJ L₁
  have hc₂ := reassoc_of% (pullbackCompIsoOfCommSq_cube_comm h
    (h.restrict V) sqF sqG sqI sqJ L₂)
  have hnatX := reassoc_of% ((pullbackCompIsoOfCommSq sqI).inv.naturality αX.inv)
  have hnatY := (pullbackCompIsoOfCommSq sqJ).hom.naturality αY.inv
  simp only [Functor.comp_map] at hnatX hnatY
  rw [← pullbackCompIsoOfCommSq_inv_app_eq_flip sqF L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqF.flip L₁,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqG L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqG.flip L₁,
    show sqF.flip.flip = sqF from rfl, show sqG.flip.flip = sqG from rfl]
  simp only [Functor.map_comp, Category.assoc]
  rw [← cancel_mono ((pullback jU).map ((pullbackCompIsoOfCommSq sqG).inv.app L₁))]
  simp only [Category.assoc, jU, Iso.hom_inv_id_app_map]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, hc₁, hc₂, Iso.hom_inv_id_app_map_assoc]
  rw [hnatX, ← Functor.map_comp_assoc, hαinv, Functor.map_comp_assoc, hnatY]

end AlgebraicGeometry.Scheme.Modules
