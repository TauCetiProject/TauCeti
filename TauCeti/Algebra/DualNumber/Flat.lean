/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.Flat.TrivSqZeroExt

/-!
# Flatness of the dual-number augmentation

`DualNumber.not_flat_fstHom` shows that the surjective augmentation `R[ε] → R`
is not flat over a nonzero commutative ring. This specializes
`TrivSqZeroExt.not_flat_fstHom` and gives a standard example of a nonflat closed
immersion on spectra. See the Stacks Project, Tag `04PS`.
-/

public section

open TrivSqZeroExt

namespace DualNumber

/-- Over a nonzero commutative ring, the dual-number augmentation is not flat. -/
theorem not_flat_fstHom (R : Type*) [CommRing R] [Nontrivial R] : ¬ (fstHom R R R).toRingHom.Flat :=
  TrivSqZeroExt.not_flat_fstHom R R

end DualNumber
