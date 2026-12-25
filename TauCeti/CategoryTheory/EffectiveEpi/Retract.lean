/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Retract

/-!
# Retracts of effective epimorphisms

In any category, a retract of an effective epimorphism in the category of arrows is an effective
epimorphism (`CategoryTheory.RetractArrow.effectiveEpi`).
-/

public section

namespace CategoryTheory.RetractArrow

variable {C : Type*} [Category* C] {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W}

/-- The effective epimorphism structure on a retract `f` of an effective epimorphism `g`. A
morphism `e` out of `X` which coequalizes the kernel pair of `f` descends along `g` after the
retraction `Z ⟶ X`; the descended morphism restricted to `Y` descends `e` along `f`. -/
noncomputable def effectiveEpiStruct (h : RetractArrow f g) [EffectiveEpi g] :
    EffectiveEpiStruct f := by
  have hd {V : C} (e : X ⟶ V)
      (w : ∀ {T : C} (g₁ g₂ : T ⟶ X), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e)
      {T : C} (a b : T ⟶ Z) (hab : a ≫ g = b ≫ g) :
      a ≫ h.r.left ≫ e = b ≫ h.r.left ≫ e := by
    simpa only [Category.assoc] using w (a ≫ h.r.left) (b ≫ h.r.left)
      (by simp only [Category.assoc, h.r_w, reassoc_of% hab])
  exact
    { desc e w := h.i.right ≫ EffectiveEpi.desc g (h.r.left ≫ e) (hd e w)
      fac e w := by
        rw [← h.i_w_assoc, EffectiveEpi.fac, h.retract_left_assoc]
        exact Category.id_comp e
      uniq e w m hm := by
        rw [← EffectiveEpi.uniq g (h.r.left ≫ e) (hd e w) (h.r.right ≫ m)
          (by rw [← h.r_w_assoc, hm]), h.retract_right_assoc]
        exact (Category.id_comp m).symm }

/-- A retract of an effective epimorphism is an effective epimorphism. -/
theorem effectiveEpi (h : RetractArrow f g) [EffectiveEpi g] : EffectiveEpi f :=
  ⟨⟨h.effectiveEpiStruct⟩⟩

end CategoryTheory.RetractArrow
