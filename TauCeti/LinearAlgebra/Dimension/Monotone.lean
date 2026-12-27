/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Dimensions in a monotone family of subspaces

The members of a monotone family of subspaces indexed by a linear order are pairwise comparable, so
the finite-dimensional ones are ordered by their dimensions (`Monotone.le_of_finrank_le`). In
particular two finite-dimensional members of the same dimension are equal.
-/

public section

open Module (finrank)

/-- In a monotone family of subspaces, a finite-dimensional member of dimension at most that of
another member is contained in it. -/
theorem Monotone.le_of_finrank_le {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [LinearOrder ι] {W : ι → Submodule K V} (hW : Monotone W) {i j : ι}
    [FiniteDimensional K (W i)] (h : finrank K (W i) ≤ finrank K (W j)) : W i ≤ W j := by
  obtain hij | hji := le_total i j
  · exact hW hij
  · exact (Submodule.eq_of_le_of_finrank_le (hW hji) h).ge
