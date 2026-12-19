/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Membership from `x + z` and `x - z`

When `2` is a unit in the scalars, `x = 2⁻¹ • ((x + z) + (x - z))`, so a submodule containing
`x + z` and `x - z` contains `x` (`Submodule.mem_of_add_mem_of_sub_mem`). This is the step that
splits an element into its components in the `±1`-eigenspaces of an involution.
-/

public section

/-- When `2` is a unit, `x = 2⁻¹ • ((x + z) + (x - z))`: a submodule containing `x + z` and
`x - z` contains `x`. -/
theorem Submodule.mem_of_add_mem_of_sub_mem {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (h2 : IsUnit (2 : R)) {N : Submodule R M} {x z : M} (hadd : x + z ∈ N)
    (hsub : x - z ∈ N) : x ∈ N := by
  obtain ⟨u, hu⟩ := h2
  have hsplit : x = (↑u⁻¹ : R) • ((x + z) + (x - z)) := by
    rw [add_add_sub_cancel, ← two_smul R x, ← hu, smul_smul, Units.inv_mul, one_smul]
  rw [hsplit]
  exact N.smul_mem _ (N.add_mem hadd hsub)
