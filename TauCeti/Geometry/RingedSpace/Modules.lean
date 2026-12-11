/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Stalk

/-!
# Comparing ringed space and sheaf-module stalk maps

A morphism of ringed spaces acts on sections by homomorphisms of commutative rings.
If a morphism of ring sheaves has this same action after forgetting commutativity, its
stalk maps used by sheaf-module pullback agree with the ringed space stalk maps.
This comparison applies to both scheme and formal-scheme pullbacks.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X Y : RingedSpace.{u}}

/-- A ring-sheaf morphism obtained by forgetting commutativity on sections has the stalk
maps of the given ringed space morphism. -/
theorem ringStalkMap_eq_stalkMap (f : X ⟶ Y)
    (φ : TauCeti.SheafOfModules.ringCatSheaf Y.sheaf ⟶
      ((Opens.map f.hom.base).sheafPushforwardContinuous RingCat.{u} _ _).obj
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
    (hφ : φ.hom = Functor.whiskerRight f.hom.c _) (x : X) :
    TauCeti.SheafOfModules.ringStalkMap φ x = f.hom.stalkMap x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  ext r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply,
    TauCeti.SheafOfModules.ringStalkMap_germ, hφ]
  exact (PresheafedSpace.stalkMap_germ_apply f.hom U x hx r).symm

end AlgebraicGeometry.RingedSpace
