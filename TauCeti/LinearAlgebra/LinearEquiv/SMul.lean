/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Inverse scaling under a linear equivalence

A linear automorphism need only act by a scalar on a single vector for the inverse
to act by the reciprocal scalar on that vector.
-/

public section

namespace LinearEquiv

/-- If a linear automorphism scales a vector by `c`, its inverse scales it by `c⁻¹`.
When `c = 0`, the vector must itself be zero. -/
theorem symm_apply_of_apply_eq_smul {K M : Type*} [DivisionSemiring K] [AddCommMonoid M]
    [Module K M] (e : M ≃ₗ[K] M) {c : K} {x : M} (h : e x = c • x) :
    e.symm x = c⁻¹ • x := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hx : x = 0 := e.injective (by simp [h])
    simp [hx]
  rw [symm_apply_eq, map_smul, h, inv_smul_smul₀ hc]

end LinearEquiv
