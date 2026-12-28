/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.RingTheory.Regular.LinearMap.Divisibility

/-!
# Divisibility of linear functionals

If a regular element `a` divides every value of a linear functional `f : M →ₗ[R] R`, then `f`
is `a` times a linear functional (`LinearMap.exists_smul_eq_of_forall_dvd`). The quotients
`f x / a` are unique because `a` is cancellable, and their uniqueness makes them linear. This is the
case of linear functionals of `IsSMulRegular.linearMap_mem_smul_top_iff`.
-/

public section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a : R}

/-- If `a` is a regular element dividing every value of a linear functional `f`, then `f` is `a`
times a linear functional. -/
theorem LinearMap.exists_smul_eq_of_forall_dvd {f : M →ₗ[R] R}
    (ha : IsLeftRegular a) (h : ∀ x, a ∣ f x) : ∃ g : M →ₗ[R] R, a • g = f := by
  refine Submodule.mem_smul_top_iff_exists.1 (ha.isSMulRegular.linearMap_mem_smul_top_iff.2 ?_)
  intro x
  obtain ⟨c, hc⟩ := h x
  exact Submodule.mem_smul_top_iff_exists.2 ⟨c, by rw [smul_eq_mul, hc]⟩
