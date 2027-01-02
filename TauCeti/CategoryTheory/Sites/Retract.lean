/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Retracts of sheaves

A retract of a presheaf which is a sheaf is a sheaf: a compatible family of sections of the
retract is glued in the larger presheaf and projected back.

## Main results

* `CategoryTheory.Presieve.IsSheafFor.of_retract`: the sheaf condition of a presheaf of types for
  a presieve passes to retracts.
* `CategoryTheory.Presheaf.IsSheaf.of_retract`: a retract of a sheaf, with values in any category,
  is a sheaf.
-/

public section

open CategoryTheory Opposite

universe w

namespace CategoryTheory

variable {C : Type*} [Category* C]

/-- The sheaf condition for a presieve passes to retracts of presheaves of types. -/
theorem Presieve.IsSheafFor.of_retract {P Q : Cᵒᵖ ⥤ Type w} {X : C} {R : Presieve X}
    (hQ : R.IsSheafFor Q) (r : Retract P Q) : R.IsSheafFor P := by
  have hr (Y : Cᵒᵖ) (s : P.obj Y) : r.r.app Y (r.i.app Y s) = s := by
    rw [← NatTrans.comp_app_apply, r.retract]
    simp
  intro x hx
  obtain ⟨t, ht, hu⟩ := hQ (x.map r.i) (hx.map r.i)
  refine ⟨r.r.app _ t, fun Y f hf ↦ ?_, fun s hs ↦ ?_⟩
  · simpa [FamilyOfElements.map, hr] using (ht.map r.r) f hf
  · rw [← hu _ (hs.map r.i), hr]

/-- **A retract of a sheaf is a sheaf**, for presheaves with values in any category. -/
theorem Presheaf.IsSheaf.of_retract {D : Type*} [Category* D] {J : GrothendieckTopology C}
    {P Q : Cᵒᵖ ⥤ D} (hQ : Presheaf.IsSheaf J Q) (r : Retract P Q) : Presheaf.IsSheaf J P :=
  fun E _ S hS ↦ (hQ E S hS).of_retract
    (r.map ((Functor.whiskeringRight _ _ _).obj (coyoneda.obj (op E))))

end CategoryTheory

end
