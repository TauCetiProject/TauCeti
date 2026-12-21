/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Compatibility of module gluings with pullback

The canonical pullback comparison gives compatible gluing data for any module on the base.
This compatibility transports along isomorphisms of base modules.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The two pullbacks of a module are compatible with the canonical comparison on a square. -/
theorem _root_.CategoryTheory.CommSq.isCompatibleGluing_refl (h : CommSq i j f g)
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

end AlgebraicGeometry.Scheme.Modules
