/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Concrete
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Injective and surjective morphisms of a concrete category are stable under retracts
-/

public section

universe v u

namespace CategoryTheory.MorphismProperty

variable (C : Type u) [Category.{v} C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]

/-- The injective morphisms of a concrete category are stable under retracts. -/
instance injective_isStableUnderRetracts :
    (MorphismProperty.injective C).IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg a b hab := by
    have hi (a : CC A) : g (h.i.left a) = h.i.right (f a) := by
      simpa only [hom_comp, Function.comp_apply] using congrArg (fun k : A ⟶ Y ↦ k a) h.i_w
    have hr (a : CC A) : h.r.left (h.i.left a) = a := by
      simpa only [hom_comp, Function.comp_apply, id_apply, Arrow.mk_left] using
        congrArg (fun k : A ⟶ A ↦ k a) h.retract_left
    rw [← hr a, ← hr b, hg ((hi a).trans ((congrArg h.i.right hab).trans (hi b).symm))]

/-- The surjective morphisms of a concrete category are stable under retracts. -/
instance surjective_isStableUnderRetracts :
    (MorphismProperty.surjective C).IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg b := by
    obtain ⟨x, hx⟩ := hg (h.i.right b)
    have hr : f (h.r.left x) = h.r.right (g x) := by
      simpa only [hom_comp, Function.comp_apply] using
        (congrArg (fun k : X ⟶ B ↦ k x) h.r_w)
    have hb : h.r.right (h.i.right b) = b := by
      simpa only [hom_comp, Function.comp_apply, id_apply, Arrow.mk_right] using
        congrArg (fun k : B ⟶ B ↦ k b) h.retract_right
    exact ⟨h.r.left x, by rw [hr, hx, hb]⟩

end CategoryTheory.MorphismProperty
