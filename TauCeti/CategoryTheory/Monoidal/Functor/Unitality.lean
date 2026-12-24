/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The unit comparison of an oplax monoidal functor and inverse left unitors

For an oplax monoidal functor `F`, the tensor comparison followed by the unit comparison carries the
image of the inverse left unitor `(λ_ X).inv : X ⟶ 𝟙_ C ⊗ X` to an inverse left unitor of the target
(`CategoryTheory.Functor.OplaxMonoidal.map_leftUnitor_inv_comp_δ_comp_η_tensorHom`). The statement
for `(λ_ X).hom` is `CategoryTheory.Functor.OplaxMonoidal.δ_comp_η_tensorHom_comp_leftUnitor_hom` in
`TauCeti.CategoryTheory.Monoidal.Functor`.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The unit comparison of an oplax monoidal functor carries the image of the inverse left unitor
`(λ_ X).inv` to the inverse left unitor of the target: for any `g : F.obj X ⟶ Y`, the composite
`F.obj X ⟶ F.obj (𝟙_ C ⊗ X) ⟶ 𝟙_ D ⊗ Y` through `η F ⊗ₘ g` is `g ≫ (λ_ Y).inv`. -/
@[reassoc]
theorem map_leftUnitor_inv_comp_δ_comp_η_tensorHom (F : C ⥤ D) [F.OplaxMonoidal]
    {X : C} {Y : D} (g : F.obj X ⟶ Y) :
    F.map (λ_ X).inv ≫ δ F (𝟙_ C) X ≫ (η F ⊗ₘ g) = g ≫ (λ_ Y).inv := by
  rw [leftUnitor_inv_naturality, left_unitality, tensorHom_def]
  simp only [Category.assoc]

end CategoryTheory.Functor.OplaxMonoidal
