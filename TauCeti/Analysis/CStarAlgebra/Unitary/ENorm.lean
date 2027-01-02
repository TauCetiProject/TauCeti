/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The extended norm of a unitary element

A unitary element `U` of a C⋆-ring has `‖U‖ₑ ≤ 1` (`CStarRing.enorm_le_one_of_mem_unitary`). This
is Mathlib's `CStarRing.norm_le_one_of_mem_unitary` for the extended norm. The trivial ring is
allowed.
-/

public section

/-- A unitary element of a C⋆-ring has extended norm at most one. -/
theorem CStarRing.enorm_le_one_of_mem_unitary {E : Type*} [NormedRing E] [StarRing E]
    [CStarRing E] {U : E} (hU : U ∈ unitary E) : ‖U‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  exact CStarRing.norm_le_one_of_mem_unitary hU
