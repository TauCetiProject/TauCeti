/-
Copyright (c) 2026 The Tau Ceti contributors, Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-! # A component criterion for the left triangle

The left triangle identity for specified unit and counit modifications of
strong transformations can be checked at each source object. Their full
modification naturality is part of the input. The component criterion proves
the left triangle identity in `StrongTrans.equivalenceMk`.
-/

public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] {F G : B ⥤ᵖ C}
  {η : F ⟶ G} {θ : G ⟶ F}

/-- The left zigzag of specified modifications is computed componentwise. -/
@[simp]
theorem leftZigzag_as_app (unit : 𝟙 F ⟶ η ≫ θ)
    (counit : θ ≫ η ⟶ 𝟙 G) (a : B) :
    (leftZigzag unit counit).as.app a =
      leftZigzag (unit.as.app a) (counit.as.app a) := by
  have ha := (leftZigzag_eq (f := η.app a) (g := θ.app a)
    (unit.as.app a) (counit.as.app a)).symm
  simpa only [leftZigzag_eq, homCategory_comp_as_app,
    whiskerRight_as_app, whiskerLeft_as_app, associator_hom_as_app] using! ha

/-- The left triangle for specified modifications holds exactly when it holds at every object. -/
theorem left_triangle_iff_components (unit : 𝟙 F ⟶ η ≫ θ)
    (counit : θ ≫ η ⟶ 𝟙 G) :
    leftZigzag unit counit = (λ_ η).hom ≫ (ρ_ η).inv ↔
      ∀ a : B, leftZigzag (unit.as.app a) (counit.as.app a) =
        (λ_ (η.app a)).hom ≫ (ρ_ (η.app a)).inv := by
  constructor
  · intro h a
    have ha := congrArg
      (fun m : (𝟙 F ≫ η) ⟶ (η ≫ 𝟙 G) => m.as.app a) h
    simpa only [leftZigzag_as_app, homCategory_comp_as_app,
      leftUnitor_hom_as_app, rightUnitor_inv_as_app] using! ha
  · intro h
    apply homCategory.ext
    intro a
    simpa only [leftZigzag_as_app, homCategory_comp_as_app,
      leftUnitor_hom_as_app, rightUnitor_inv_as_app] using! h a

end CategoryTheory.Pseudofunctor.StrongTrans
