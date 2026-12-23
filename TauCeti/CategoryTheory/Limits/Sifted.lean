/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Sifted

/-!
# Objects of a sifted category

Two objects of a sifted category have maps to a common object. For filtered categories this is
Mathlib's `CategoryTheory.IsFilteredOrEmpty.cocone_objs`.

## Main results

* `TauCeti.CategoryTheory.IsSiftedOrEmpty.cocone_objs`: two objects have maps to a common object.
-/

public section

open CategoryTheory

namespace TauCeti.CategoryTheory

/-- Two objects of a sifted category have maps to a common object. -/
theorem IsSiftedOrEmpty.cocone_objs {C : Type*} [Category* C] [IsSiftedOrEmpty C] (X Y : C) :
    ∃ (Z : C) (_ : X ⟶ Z) (_ : Y ⟶ Z), True := by
  obtain ⟨Z⟩ : Nonempty (StructuredArrow (X, Y) (Functor.diag C)) := inferInstance
  exact ⟨Z.right, Z.hom.1, Z.hom.2, trivial⟩

end TauCeti.CategoryTheory
