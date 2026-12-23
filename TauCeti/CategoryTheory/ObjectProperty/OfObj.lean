/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.Data.Set.CoeSort

/-!
# Objects isomorphic to a member of a family

For a family `X` of objects, the isomorphism closure of `ObjectProperty.ofObj X` consists of the
objects isomorphic to some `X i` (`CategoryTheory.ObjectProperty.isoClosure_ofObj_iff`). For the
subfamily indexed by a set `S`, the index can be taken in `S`
(`CategoryTheory.ObjectProperty.isoClosure_ofObj_subtype_iff`).
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {ι : Type*} (X : ι → C) {Y : C}

/-- An object is in the isomorphism closure of a family exactly when it is isomorphic to a member of
the family. -/
lemma isoClosure_ofObj_iff : (ofObj X).isoClosure Y ↔ ∃ i, Nonempty (Y ≅ X i) := by
  constructor
  · rintro ⟨_, ⟨i⟩, e⟩
    exact ⟨i, e⟩
  · rintro ⟨i, e⟩
    exact ⟨X i, ofObj_apply X i, e⟩

/-- An object is in the isomorphism closure of the subfamily indexed by a set `S` exactly when it is
isomorphic to `X i` for some `i ∈ S`. -/
lemma isoClosure_ofObj_subtype_iff {S : Set ι} :
    (ofObj fun i : S => X i).isoClosure Y ↔ ∃ i ∈ S, Nonempty (Y ≅ X i) := by
  rw [isoClosure_ofObj_iff, Subtype.exists]
  simp only [exists_prop]

end CategoryTheory.ObjectProperty
