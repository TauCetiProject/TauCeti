/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# The standard Specht basis over commutative rings

The ambient recovery map reconstructs Specht vectors over any commutative ring. For the shape
`(2, 1)` the same standard tableaux index bases over `ℤ` and in characteristic two.
-/

open scoped BigOperators

namespace TauCeti.Examples

variable {R : Type*} [CommRing R]

/-- Reading a Specht vector in the permutation module and expanding it gives the original vector. -/
example (μ : YoungDiagram) (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    ∑ T, standardPolytabloidCoords R μ v T • standardPolytabloidBasis (R := R) μ T = v := by
  simp

/-- The freeness instance also applies to the bundled representation of a partition. -/
example {n : ℕ} (μ : n.Partition) : Module.Free R (spechtModule (R := R) μ) :=
  inferInstance

/-- The integral rank of the augmentation module of shape `(2, 1)` is still the dimension in
characteristic two, where the signs in a polytabloid coincide. -/
example :
    Module.finrank (ZMod 2) (spechtModule (R := ZMod 2) (Nat.Partition.singletonSecondRow 1)) =
      2 := by
  rw [finrank_spechtModule, ← finrank_spechtModule (R := ℤ)]
  exact finrank_spechtModule_singletonSecondRow (R := ℤ) 1

end TauCeti.Examples
