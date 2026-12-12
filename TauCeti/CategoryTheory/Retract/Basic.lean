/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract

/-!
# Retracts

This module extends `Mathlib.CategoryTheory.Retract` with two composition lemmas.

* `CategoryTheory.Retract.r_comp_i_idempotent`: the ambient idempotence equation of a retract.
* `CategoryTheory.Retract.preimage_comp_preimage`: composition of preimages of transition maps
  between objects in the image of a fully faithful functor that share a common retract.
-/

public section

namespace CategoryTheory.Retract

variable {C : Type*} [Category* C]

/-- The projection followed by the inclusion of a `Retract` is idempotent. -/
theorem r_comp_i_idempotent {X Y : C} (e : Retract X Y) :
    (e.r ≫ e.i) ≫ (e.r ≫ e.i) = e.r ≫ e.i := by
  simp only [Category.assoc, Retract.retract_assoc]

/-- If `Q` is a common retract of three objects in the image of a fully faithful functor `F`,
the preimages of `s₁.r ≫ s₂.i` and `s₂.r ≫ s₃.i` compose to the preimage of `s₁.r ≫ s₃.i`. -/
@[reassoc (attr := simp)]
theorem preimage_comp_preimage {D : Type*} [Category* D] {F : C ⥤ D} [F.Full] [F.Faithful]
    {Q : D} {A₁ A₂ A₃ : C}
    (s₁ : Retract Q (F.obj A₁)) (s₂ : Retract Q (F.obj A₂)) (s₃ : Retract Q (F.obj A₃)) :
    F.preimage (s₁.r ≫ s₂.i) ≫ F.preimage (s₂.r ≫ s₃.i) = F.preimage (s₁.r ≫ s₃.i) :=
  F.map_injective (by simp)

end CategoryTheory.Retract
