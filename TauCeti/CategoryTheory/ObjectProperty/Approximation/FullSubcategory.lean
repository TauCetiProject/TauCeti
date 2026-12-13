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
full subcategory on `Q` as in the ambient category. Composing with a `Q`-approximation then
extends the construction to arbitrary ambient objects.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {P Q : ObjectProperty C}

/-- For `P ≤ Q`, a right `P`-approximation of the source of a right `Q`-approximation
gives a right `P`-approximation of the original object by composition. -/
@[to_dual (reorder := X M)
  /-- For `P ≤ Q`, a left `P`-approximation of the target of a left `Q`-approximation
  gives a left `P`-approximation of the original object by composition. -/]
theorem IsRightApproximation.comp {X Y M : C} {f : X ⟶ Y} {g : Y ⟶ M}
    (hf : P.IsRightApproximation f) (hg : Q.IsRightApproximation g)
    (h : ∀ Z, P Z → Q Z) :
    P.IsRightApproximation (f ≫ g) := by
  refine IsRightApproximation.mk hf.prop fun Z hZ k ↦ ?_
  obtain ⟨a, ha⟩ := hg.factors (h Z hZ) k
  obtain ⟨b, hb⟩ := hf.factors hZ a
  exact ⟨b, by rw [← Category.assoc, hb, ha]⟩

/-- A right approximation inside a full subcategory is precisely a right approximation on
underlying maps when all approximating objects belong to the subcategory. -/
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

/-- A left approximation inside a full subcategory is precisely a left approximation on
underlying maps when all approximating objects belong to the subcategory. -/
theorem isLeftApproximation_inverseImage_ι_iff (h : P ≤ Q)
    {M X : Q.FullSubcategory} (f : M ⟶ X) :
    (P.inverseImage Q.ι).IsLeftApproximation f ↔ P.IsLeftApproximation f.hom := by
  constructor
  · intro hf
    refine IsLeftApproximation.mk hf.prop fun Y hY g ↦ ?_
    obtain ⟨k, hk⟩ := hf.factors (Y := ⟨Y, h Y hY⟩) hY (homMk g)
    exact ⟨k.hom, by simpa using congrArg InducedCategory.Hom.hom hk⟩
  · intro hf
    refine IsLeftApproximation.mk hf.prop fun Y hY g ↦ ?_
    obtain ⟨k, hk⟩ := hf.factors hY g.hom
    exact ⟨homMk k, Q.hom_ext (by simpa using hk)⟩

end CategoryTheory.ObjectProperty
