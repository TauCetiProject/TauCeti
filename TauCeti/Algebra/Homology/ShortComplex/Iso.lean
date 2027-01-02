/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Replacing a term of a short exact sequence by an isomorphic object

A short complex isomorphic to a short exact one is short exact, by Mathlib's
`CategoryTheory.ShortComplex.shortExact_of_iso`. This file gives the case in which only the last
term changes. It holds in any category with zero morphisms.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.comp_iso_hom`: replacing the last term of a short exact
  sequence by an isomorphic object keeps it short exact.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- Replacing the last term of a short exact sequence by an isomorphic object keeps it short
exact. -/
lemma comp_iso_hom {S : ShortComplex C} (hS : S.ShortExact) {Z : C} (e : S.X₃ ≅ Z) :
    (ShortComplex.mk S.f (S.g ≫ e.hom)
      (by rw [← Category.assoc, S.zero, zero_comp])).ShortExact :=
  shortExact_of_iso (S₁ := S) (isoMk (Iso.refl _) (Iso.refl _) e
    ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)) hS

end CategoryTheory.ShortComplex.ShortExact
