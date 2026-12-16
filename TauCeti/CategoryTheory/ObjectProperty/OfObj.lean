/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Left orthogonality to an indexed family

For a family given by a function into a category, left orthogonality to its image can be
tested on the original indices. Restricting to the complement of a set gives a support test.
-/

public section

open CategoryTheory

namespace TauCeti

variable {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {J : Type*} (E : J → C) (M : C)

/-- Left orthogonality to a family can be checked on its members. -/
theorem leftOrthogonal_ofObj_iff :
    (ObjectProperty.ofObj E).leftOrthogonal M ↔ ∀ j (f : M ⟶ E j), f = 0 := by
  refine ⟨fun h j f ↦ h f ⟨j⟩, ?_⟩
  rintro h _ f ⟨j⟩
  exact h j f

/-- The left orthogonal of the excluded objects consists of objects whose nonzero
maps to the family all have allowed labels. -/
theorem leftOrthogonal_ofObj_compl_iff (s : Set J) :
    (ObjectProperty.ofObj fun j : {j // j ∉ s} ↦ E j).leftOrthogonal M ↔
      ∀ j, (∃ f : M ⟶ E j, f ≠ 0) → j ∈ s := by
  rw [leftOrthogonal_ofObj_iff]
  constructor
  · rintro h j ⟨f, hf⟩
    by_contra hj
    exact hf (h ⟨j, hj⟩ f)
  · intro h j f
    by_contra hf
    exact j.property (h j ⟨f, hf⟩)

end TauCeti
