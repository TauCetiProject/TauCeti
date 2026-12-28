/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
public import Mathlib.CategoryTheory.FinCategory.Basic

/-!
# The truncated simplex category is finite

For every `n`, the full subcategory of the simplex category on the objects `⦋0⦌, …, ⦋n⦌` is a
finite category.
-/

public section

open CategoryTheory

namespace SimplexCategory.Truncated

/-- The `n`-truncated simplex category is a finite category. -/
noncomputable instance finCategory (n : ℕ) : FinCategory (Truncated n) where
  fintypeObj := @Fintype.ofFinite _ <|
    Finite.of_injective (fun X ↦ (⟨X.obj.len, Nat.lt_succ_of_le X.property⟩ : Fin (n + 1)))
      fun X Y h ↦ ObjectProperty.FullSubcategory.ext (by ext; exact Fin.mk.inj h)
  fintypeHom X Y := @Fintype.ofFinite _ <|
    Finite.of_injective (fun f ↦ f.hom) fun _ _ h ↦ ObjectProperty.hom_ext _ h

end SimplexCategory.Truncated
