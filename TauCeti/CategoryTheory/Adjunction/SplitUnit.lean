/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Adjunctions whose unit has a natural retraction

Let `F` be left adjoint to `G`, and let the unit `𝟭 C ⟶ F ⋙ G` have a natural retraction. Then each
object `X` is a retract of `G (F X)`, naturally in `X`. So `F` is faithful and reflects
isomorphisms.

## Main results

* `CategoryTheory.Adjunction.faithful_of_unit_comp_eq_id`: the left adjoint is faithful.
* `CategoryTheory.Adjunction.reflectsIsomorphisms_of_unit_comp_eq_id`: the left adjoint reflects
  isomorphisms.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
  {s : F ⋙ G ⟶ 𝟭 C} (hs : adj.unit ≫ s = 𝟙 (𝟭 C))

include adj hs

/-- A left adjoint is faithful if the unit of the adjunction has a natural retraction. -/
theorem faithful_of_unit_comp_eq_id : F.Faithful :=
  have (X : C) : Mono (adj.unit.app X) := mono_of_mono_fac (congr_app hs X)
  adj.faithful_L_of_mono_unit_app

/-- A left adjoint reflects isomorphisms if the unit of the adjunction has a natural retraction. A
morphism `f` is then a retract of `G (F f)`. -/
theorem reflectsIsomorphisms_of_unit_comp_eq_id : F.ReflectsIsomorphisms where
  reflects {_ _} f _ :=
    (MorphismProperty.isomorphisms C).of_retract
      (((evaluation C C).map f).retractArrowApp (Retract.mk adj.unit s hs))
      (inferInstanceAs (IsIso (G.map (F.map f))))

end CategoryTheory.Adjunction
