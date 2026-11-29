/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Rescaling linear maps by a unit

Scaling a semilinear map by a unit acting through the target semiring preserves its range
(`LinearMap.range_smul_of_isUnit`) and its exactness with a following semilinear map
(`LinearMap.exact_smul_left_iff`). Unit scaling for linear maps over a commutative semiring
also preserves bijectivity (`LinearMap.bijective_smul_iff`) and exactness when scaling the
second map (`LinearMap.exact_smul_right_iff`). Over a field, every nonzero scalar is a unit,
for instance the signs `(-1) ^ m` relating the principal symbol of a formal adjoint to the
adjoint of a principal symbol.
-/

public section

open Function
open scoped Pointwise

namespace LinearMap

section Semilinear

variable {C R S M N : Type*} [Monoid C] [Semiring R] [Semiring S]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
  [DistribMulAction C N] [SMulCommClass S C N] [SMul C S] [IsScalarTower C S N]
  {σ : R →+* S} {c : C}

/-- Scaling a semilinear map by a unit acting through the target semiring preserves its range. -/
theorem range_smul_of_isUnit [RingHomSurjective σ] (f : M →ₛₗ[σ] N) (hc : IsUnit c) :
    range (c • f) = range f := by
  let := SMulCommClass.symm S C N
  calc
    range (c • f) = range ((DistribSMul.toLinearMap S N c).comp f) := rfl
    _ = c • range f := by rw [range_comp, Submodule.pointwise_smul_def]
    _ = range f := Submodule.smul_eq_self_of_isUnit hc

/-- Multiplying the first map of a semilinear pair by a unit acting through its target semiring
preserves exactness. -/
theorem exact_smul_left_iff {T P : Type*} [Semiring T] [AddCommMonoid P] [Module T P]
    {τ : S →+* T} (hc : IsUnit c) (f : M →ₛₗ[σ] N) (g : N →ₛₗ[τ] P) :
    Exact (c • f) g ↔ Exact f g := by
  let := SMulCommClass.symm S C N
  have hker : c • (g.ker : Set N) = g.ker := by
    rw [← Submodule.coe_pointwise_smul, Submodule.smul_eq_self_of_isUnit hc]
  simp only [Exact, ← mem_ker, ← SetLike.mem_coe, ← Set.ext_iff, coe_smul, Pi.smul_def,
    Set.range_smul]
  conv_lhs => rw [← hker, hc.smul_left_cancel]

end Semilinear

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P] {c : R}

/-- Multiplying a linear map by a unit does not change its bijectivity. -/
theorem bijective_smul_iff (hc : IsUnit c) (f : M →ₗ[R] N) : Bijective (c • f) ↔ Bijective f := by
  rw [coe_smul]
  exact Bijective.of_comp_iff' hc.smul_bijective f

/-- Multiplying the second map of a pair by a unit does not change exactness. -/
theorem exact_smul_right_iff (hc : IsUnit c) (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Exact f (c • g) ↔ Exact f g := by
  simp only [Exact, coe_smul, Pi.smul_apply, hc.smul_eq_zero]

end LinearMap
