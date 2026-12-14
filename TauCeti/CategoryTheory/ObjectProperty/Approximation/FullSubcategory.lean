/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Approximation

/-!
# Approximations in nested full subcategories

For `P ≤ Q`, testing a `P`-approximation between objects of `Q` gives the same result in the
full subcategory on `Q` as in the ambient category.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {P Q : ObjectProperty C}

-- The underlying map of a morphism in the dual category has its endpoints exchanged.
attribute [to_dual self (reorder := X Y)] InducedCategory.Hom
attribute [to_dual self] homMk hom_ext

/-- A right approximation inside a full subcategory is precisely a right approximation on
underlying maps when all approximating objects belong to the subcategory. -/
@[to_dual (reorder := X M) isLeftApproximation_inverseImage_ι_iff
  /-- A left approximation inside a full subcategory is precisely a left approximation on
  underlying maps when all approximating objects belong to the subcategory. -/]
theorem isRightApproximation_inverseImage_ι_iff (h : P ≤ Q)
    {X M : Q.FullSubcategory} (f : X ⟶ M) :
    (P.inverseImage Q.ι).IsRightApproximation f ↔ P.IsRightApproximation f.hom := by
  constructor
  · intro hf
    refine IsRightApproximation.mk hf.prop fun Y hY g ↦ ?_
    obtain ⟨k, hk⟩ := hf.factors (Y := ⟨Y, h Y hY⟩) hY (homMk g)
    exact ⟨k.hom, by simpa using congrArg InducedCategory.Hom.hom hk⟩
  · intro hf
    refine IsRightApproximation.mk hf.prop fun Y hY g ↦ ?_
    obtain ⟨k, hk⟩ := hf.factors hY g.hom
    exact ⟨homMk k, Q.hom_ext (by simpa using hk)⟩

end CategoryTheory.ObjectProperty
