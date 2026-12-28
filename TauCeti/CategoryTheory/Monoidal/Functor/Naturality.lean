/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Naturality of the iterated tensorator of a lax monoidal functor

For a lax monoidal functor `F`, the morphism `F X ⊗ F Y ⊗ F Z ⟶ F (X ⊗ Y ⊗ Z)` that is composed
of two tensorators is natural in the three objects
(`CategoryTheory.Functor.LaxMonoidal.tensorHom_comp_whiskerLeft_μ_comp_μ`).
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The iterated tensorator `F X ⊗ F Y ⊗ F Z ⟶ F (X ⊗ Y ⊗ Z)` is natural in the three objects. -/
@[reassoc]
theorem tensorHom_comp_whiskerLeft_μ_comp_μ (F : C ⥤ D) [F.LaxMonoidal] {X X' Y Y' Z Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (F.map f ⊗ₘ F.map g ⊗ₘ F.map h) ≫ F.obj X' ◁ μ F Y' Z' ≫ μ F X' (Y' ⊗ Z') =
      F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) ≫ F.map (f ⊗ₘ g ⊗ₘ h) := by
  rw [← μ_natural, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, μ_natural, Category.comp_id, Category.id_comp]

end CategoryTheory.Functor.LaxMonoidal
