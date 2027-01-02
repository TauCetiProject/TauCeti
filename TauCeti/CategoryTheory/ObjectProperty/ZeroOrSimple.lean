/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Simple

/-!
# The objects that are zero or simple

The objects of a category with zero morphisms that are zero or simple form a class closed under
subobjects, and, in an abelian category, under quotients: a nonzero subobject (or quotient) of a
simple object is isomorphic to it.

## Main definitions

* `CategoryTheory.ObjectProperty.isZeroOrSimple`: the objects that are zero or simple.

## Main results

* `CategoryTheory.ObjectProperty.isZeroOrSimple` is closed under subobjects, and under quotients
  in an abelian category.
-/

public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C]

/-- The objects that are zero or simple. -/
def isZeroOrSimple : ObjectProperty C := fun Y ↦ IsZero Y ∨ Simple Y

/-- An object is zero or simple in the sense of `isZeroOrSimple` exactly when it is zero or
simple. -/
@[simp]
theorem isZeroOrSimple_iff (Y : C) : isZeroOrSimple Y ↔ IsZero Y ∨ Simple Y := Iff.rfl

/-- A simple object is zero or simple. -/
theorem isZeroOrSimple_of_simple (Y : C) [Simple Y] : isZeroOrSimple Y := Or.inr ‹_›

/-- A subobject of an object that is zero or simple is zero or simple: a nonzero monomorphism
into a simple object is an isomorphism. -/
instance : (isZeroOrSimple (C := C)).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    refine hY.elim (fun hY ↦ Or.inl (hY.of_mono f)) fun _ ↦ ?_
    by_cases hf : f = 0
    · exact Or.inl (IsZero.of_mono_eq_zero f hf)
    · have := isIso_of_mono_of_ne_zero hf
      exact Or.inr (Simple.of_iso (asIso f))

end HasZeroMorphisms

/-- In an abelian category, a quotient of an object that is zero or simple is zero or simple: a
nonzero epimorphism out of a simple object is an isomorphism. -/
instance [Abelian C] : (isZeroOrSimple (C := C)).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    refine hX.elim (fun hX ↦ Or.inl (hX.of_epi f)) fun _ ↦ ?_
    by_cases hf : f = 0
    · exact Or.inl (IsZero.of_epi_eq_zero f hf)
    · have := isIso_of_epi_of_ne_zero hf
      exact Or.inr (Simple.of_iso (asIso f).symm)

end CategoryTheory.ObjectProperty
