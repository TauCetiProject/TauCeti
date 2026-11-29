/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic

/-!
# Separating families up to isomorphism

A separating family can be replaced by any family containing an isomorphic copy of
each of its members.
-/

public section

namespace CategoryTheory.ObjectProperty

open Category

/-- A family is separating if every member of a separating family is isomorphic to
a member of it. -/
lemma IsSeparating.of_le_isoClosure {C : Type*} [Category* C] {P Q : ObjectProperty C}
    (hP : P.IsSeparating) (hPQ : P ≤ Q.isoClosure) : Q.IsSeparating := by
  intro X Y f g h
  apply hP f g
  intro A hA a
  obtain ⟨B, hB, ⟨e⟩⟩ := hPQ A hA
  simpa only [← assoc, Iso.hom_inv_id, id_comp] using
    congrArg (e.hom ≫ ·) (h B hB (e.inv ≫ a))

end CategoryTheory.ObjectProperty
