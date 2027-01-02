/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Vanishing of maps into modules annihilated by an ideal

If a left ideal `I` satisfies `I • N = N` and annihilates `M`, then every linear map
from `N` to `M` vanishes. The source may in particular be `I` itself when `I` is idempotent.
-/

public section

/-- A linear map vanishes if a left ideal generates the source by its action
and annihilates the target. -/
theorem LinearMap.eq_zero_of_smul_top_eq_top_of_isTorsionBySet {A N M : Type*} [Semiring A]
    [AddCommMonoid N] [Module A N] [AddCommMonoid M] [Module A M] {I : Ideal A}
    (hN : I • (⊤ : Submodule A N) = ⊤) (hM : Module.IsTorsionBySet A M (I : Set A))
    (f : N →ₗ[A] M) : f = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hN]
  refine Submodule.smul_le.mpr fun a ha x _ ↦ ?_
  rw [LinearMap.mem_ker, map_smul]
  exact hM (a := ⟨a, ha⟩)
