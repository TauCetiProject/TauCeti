/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Subobjects of a simple object

A simple object of a category with zero morphisms has at most two subobjects: itself, and one with
zero arrow. So it has finitely many subobjects (`CategoryTheory.finite_subobject_of_simple`), and it
is Noetherian and Artinian. No zero object is needed. In a category with a zero object, Mathlib's
`IsSimpleOrder (Subobject X)` says that there are exactly two.

## Main results

* `CategoryTheory.finite_subobject_of_simple`: a simple object has finitely many subobjects.
* `CategoryTheory.isNoetherianObject_of_simple`, `CategoryTheory.isArtinianObject_of_simple`: a
  simple object is Noetherian and Artinian.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (X : C) [Simple X]

/-- A simple object has finitely many subobjects. -/
instance finite_subobject_of_simple : Finite (Subobject X) := by
  -- A subobject other than `⊤` has zero arrow, so it lies below every subobject.
  have key {A : Subobject X} (hA : A ≠ ⊤) (B : Subobject X) : A ≤ B := by
    have h : A.arrow = 0 :=
      mono_to_simple_zero_of_not_iso fun h ↦ hA ((Subobject.isIso_arrow_iff_eq_top A).1 h)
    exact Subobject.le_of_comm 0 (by simp [h])
  refine .of_injective (fun A : Subobject X ↦ A = ⊤) fun A B h ↦ ?_
  by_cases hA : A = ⊤
  · exact hA.trans (h.mp hA).symm
  · exact le_antisymm (key hA B) (key (fun hB ↦ hA (h.mpr hB)) A)

/-- A simple object is Noetherian. -/
instance isNoetherianObject_of_simple : IsNoetherianObject X where
  -- `isNoetherianObject X` is `WellFoundedGT (Subobject X)` by definition.
  prop := inferInstanceAs (WellFoundedGT (Subobject X))

/-- A simple object is Artinian. -/
instance isArtinianObject_of_simple : IsArtinianObject X where
  -- `isArtinianObject X` is `WellFoundedLT (Subobject X)` by definition.
  prop := inferInstanceAs (WellFoundedLT (Subobject X))

end CategoryTheory
