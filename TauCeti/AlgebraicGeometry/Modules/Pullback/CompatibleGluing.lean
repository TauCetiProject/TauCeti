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
This compatibility transports along isomorphisms of base modules.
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

end AlgebraicGeometry.Scheme.Modules
