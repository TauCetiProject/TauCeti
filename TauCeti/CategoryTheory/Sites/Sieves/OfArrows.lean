/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sieves.Presieve

/-!
# Transport along membership in an indexed presieve

An arrow `g` of `Presieve.ofArrows X f` is one of the arrows `f i` up to an `eqToHom`. So any
construction depending on an arrow and its source, such as the map of prime spectra induced by a
ring map, has the same range for `g` as for some `f i`.

## Main statements

* `CategoryTheory.Presieve.ofArrows.exists_range_eq`: ranges of maps attached to the arrows of an
  indexed presieve are ranges for some indexed arrow.
-/

public section

namespace CategoryTheory.Presieve

/-- **Ranges along an indexed presieve.** Let `φ` assign to every arrow `g : Y ⟶ S` a function
`T Y → Z`, for some type `T Y` attached to its source. If `g` belongs to `Presieve.ofArrows X f`,
then the range of `φ g` is the range of `φ (f i)` for some index `i`. For example, `T Y` may be
the prime spectrum of `Y` and `φ g` the induced map of prime spectra. -/
lemma ofArrows.exists_range_eq {C : Type*} [Category* C] {S : C} {ι : Type*} {X : ι → C}
    {f : ∀ i, X i ⟶ S} {T : C → Type*} {Z : Type*} (φ : ∀ ⦃Y : C⦄, (Y ⟶ S) → T Y → Z) {Y : C}
    {g : Y ⟶ S} (hg : Presieve.ofArrows X f g) : ∃ i, Set.range (φ g) = Set.range (φ (f i)) := by
  obtain ⟨i⟩ := hg
  exact ⟨i, rfl⟩

end CategoryTheory.Presieve
