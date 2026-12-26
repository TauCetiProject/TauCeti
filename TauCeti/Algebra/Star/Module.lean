/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module

/-!
# The submodule of skew-adjoint elements of a star module

Mathlib defines the submodule `skewAdjoint.submodule R A` of the elements `x` of a star module `A`
with `star x = -x`. This file describes its elements and its underlying additive subgroup. The
latter is the skew-adjoint counterpart of Mathlib's `selfAdjoint.toAddSubgroup_submodule`.

## Main results

* `skewAdjoint.mem_submodule`: `x` is in `skewAdjoint.submodule R A` exactly when `star x = -x`.
* `skewAdjoint.toAddSubgroup_submodule`: the underlying additive subgroup is `skewAdjoint A`.
-/

public section

/-- An element of a star module is in the submodule of skew-adjoint elements exactly when
`star x = -x`. -/
theorem skewAdjoint.mem_submodule {R A : Type*} [Semiring R] [StarMul R] [TrivialStar R]
    [AddCommGroup A] [Module R A] [StarAddMonoid A] [StarModule R A] {x : A} :
    x ∈ skewAdjoint.submodule R A ↔ star x = -x :=
  -- `skewAdjoint.submodule R A` is defined with the elements of `skewAdjoint A`.
  (skewAdjoint.mem_iff : x ∈ skewAdjoint A ↔ star x = -x)

/-- The additive subgroup underlying the submodule of skew-adjoint elements is `skewAdjoint A`. -/
@[simp]
theorem skewAdjoint.toAddSubgroup_submodule (R A : Type*) [Ring R] [StarMul R] [TrivialStar R]
    [AddCommGroup A] [Module R A] [StarAddMonoid A] [StarModule R A] :
    (skewAdjoint.submodule R A).toAddSubgroup = skewAdjoint A := by
  ext x
  rw [Submodule.mem_toAddSubgroup, skewAdjoint.mem_submodule, skewAdjoint.mem_iff]
