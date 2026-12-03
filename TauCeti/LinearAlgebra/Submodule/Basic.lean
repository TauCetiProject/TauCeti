/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Span.Basic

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
  have hfin : (Set.univ : Set V).Finite := by
    refine (Set.finite_iUnion (f := fun U : Set.range (fun v : V ↦ Submodule.span K {v}) ↦
        (U.val : Set V)) fun U ↦ ?_).subset fun v _ ↦
      Set.mem_iUnion.2 ⟨⟨Submodule.span K {v}, v, rfl⟩,
        Submodule.subset_span (Set.mem_singleton v)⟩
    rcases U.property with ⟨v, hv⟩
    rw [← hv]
    exact (Set.finite_range fun c : K ↦ c • v).subset fun x hx ↦
      Submodule.mem_span_singleton.1 hx
  exact Set.finite_univ_iff.1 hfin

end TauCeti
