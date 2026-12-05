/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Basic submodule lemmas

Membership in a submodule splits into membership of the parts scaled by `r` and `1 - r`,
without requiring `r` to be idempotent, and a module with finitely many submodules over a finite
semiring is finite (`TauCeti.finite_of_finite_submodule`).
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

namespace TauCeti

/-- A module with finitely many submodules over a finite semiring is finite. -/
theorem finite_of_finite_submodule {K V : Type*} [Semiring K] [Finite K]
    [AddCommMonoid V] [Module K V] [Finite (Submodule K V)] : Finite V := by
  have : IsNoetherian K V := isNoetherian_mk Finite.to_wellFoundedGT
  exact Module.finite_of_finite K

end TauCeti
