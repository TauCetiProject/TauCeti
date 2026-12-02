/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Submodule membership and complementary scalars

Membership in a submodule splits into membership of the parts scaled by `r` and `1 - r`,
without requiring `r` to be idempotent.
-/

public section

namespace Submodule

/-- A vector belongs to a submodule exactly when both complementary scalar parts do. -/
theorem mem_iff_smul_mem_and_one_sub_smul_mem {R M : Type*} [Ring R] [AddCommMonoid M]
    [Module R M] (L : Submodule R M) (r : R) {y : M} :
    y ∈ L ↔ r • y ∈ L ∧ (1 - r) • y ∈ L := by
  refine ⟨fun hy ↦ ⟨L.smul_mem r hy, L.smul_mem (1 - r) hy⟩, fun h ↦ ?_⟩
  simpa only [smul_add_one_sub_smul] using L.add_mem h.1 h.2

end Submodule
