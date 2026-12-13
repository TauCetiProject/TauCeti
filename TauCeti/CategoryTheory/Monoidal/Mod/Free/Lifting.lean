/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Lifting properties of free module maps

Over a cartesian monoidal category, the free module functor preserves and reflects
left lifting classes against maps detected by the forgetful functor.
-/

public section

open CategoryTheory MonoidalCategory MonObj CartesianMonoidalCategory MorphismProperty

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (G : C) [MonObj G]

/-- A free module map lifts against all module maps lying over `T` exactly when the
map on its generators lifts against `T`. -/
theorem llp_freeMod_map_iff (T : MorphismProperty C) {A B : C} (i : A ⟶ B) :
    (T.inverseImage (Mod.forget G)).llp ((freeMod G).map i) ↔ T.llp i := by
  constructor
  · intro h E Y p hp
    let V : Mod C G := { X := E, mod := ModObj.trivialAction G E }
    let W : Mod C G := { X := Y, mod := ModObj.trivialAction G Y }
    let f : V ⟶ W := Mod.Hom.mk' p (whiskerLeft_snd G p).symm
    exact ((freeModAdjunction G).hasLiftingProperty_iff i f).mp (h f hp)
  · intro h E Y p hp
    exact ((freeModAdjunction G).hasLiftingProperty_iff i p).mpr (h p.hom hp)

end TauCeti
