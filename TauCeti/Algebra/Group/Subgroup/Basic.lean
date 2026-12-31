/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Testing subgroup inclusion

When `H ≤ U`, one can test `H ≤ K` on the nonidentity elements of `U`.
-/

public section

/-- To prove `H ≤ K` given `H ≤ U`, it suffices to test nonidentity elements of `U`. -/
@[to_additive /-- To prove `H ≤ K` given `H ≤ U`, it suffices to test nonzero elements of `U`. -/]
theorem Subgroup.le_of_forall_ne_one {G : Type*} [Group G] {U H K : Subgroup G} (hle : H ≤ U)
    (h : ∀ u : U, (u : G) ≠ 1 → (u : G) ∈ H → (u : G) ∈ K) : H ≤ K := by
  intro g hg
  by_cases hg1 : g = 1
  · exact hg1.symm ▸ one_mem _
  exact h ⟨g, hle hg⟩ hg1 hg
