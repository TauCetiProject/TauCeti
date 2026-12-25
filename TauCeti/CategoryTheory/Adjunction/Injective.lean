/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Right adjoints with injective values

If `L ⊣ R` and `L` preserves monomorphisms, then `R` preserves injective objects
(`CategoryTheory.Adjunction.map_injective`). This file records the variant in which `L` sends
every monomorphism to a split monomorphism: then `R` sends every object to an injective object.
-/

public section

namespace CategoryTheory.Adjunction

/-- If the left adjoint `L` of an adjunction `L ⊣ R` sends every monomorphism to a split
monomorphism, then `R.obj X` is injective for every object `X`. -/
theorem injective_obj_of_isSplitMono_map {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (h : ∀ ⦃a b : C⦄ (f : a ⟶ b) [Mono f], IsSplitMono (L.map f)) (X : D) :
    Injective (R.obj X) where
  factors g f _ := by
    have := h f
    refine ⟨adj.homEquiv _ _ (retraction (L.map f) ≫ (adj.homEquiv _ _).symm g), ?_⟩
    rw [← adj.homEquiv_naturality_left, IsSplitMono.id_assoc, Equiv.apply_symm_apply]

end CategoryTheory.Adjunction
