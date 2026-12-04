/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal natural transformations and the oplax tensor comparisons

A monoidal natural transformation between strong monoidal functors commutes with the oplax
tensor comparisons `δ` as well as with the lax ones `μ`.

## Main declarations

* `CategoryTheory.NatTrans.IsMonoidal.δ_comp_tensorHom_app`.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.NatTrans.IsMonoidal

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal natural transformation between strong monoidal functors commutes with the oplax
tensor comparisons `δ`. -/
@[reassoc]
theorem δ_comp_tensorHom_app {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [τ.IsMonoidal]
    (X Y : C) : δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ G X Y := by
  rw [← cancel_epi (μ F X Y), Functor.Monoidal.μ_δ_assoc, IsMonoidal.tensor_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id]

end CategoryTheory.NatTrans.IsMonoidal
