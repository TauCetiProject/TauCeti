/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Action.Defs

/-!
# Two-sided translates of subgroup elements

For a subgroup `A` of a group `G` and elements `u`, `s`, `t` of `A`, the product
`σ * u * s * t⁻¹` lies in the left coset `σ • A`; in particular it lies in `A` exactly when `σ`
does.

## Main statements

* `Subgroup.mul_mul_mul_inv_mem_smul_coe`: `σ * u * s * t⁻¹ ∈ σ • A` for `u`, `s`, `t ∈ A`.
* `Subgroup.mul_mul_mul_inv_notMem_of_notMem`: `σ * u * s * t⁻¹ ∉ A` for `σ ∉ A` and
  `u`, `s`, `t ∈ A`.
-/

public section

open Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

/-- When `u`, `s` and `t` lie in a subgroup `A`, the element `σ * u * s * t⁻¹` lies in the coset
`σ • A`. -/
theorem mul_mul_mul_inv_mem_smul_coe {A : Subgroup G} {σ u s t : G} (hu : u ∈ A) (hs : s ∈ A)
    (ht : t ∈ A) : σ * u * s * t⁻¹ ∈ σ • (A : Set G) :=
  ⟨u * s * t⁻¹, A.mul_mem (A.mul_mem hu hs) (A.inv_mem ht), by simp [mul_assoc]⟩

/-- If `σ ∉ K` while `u`, `s` and `t` lie in `K`, then `σ * u * s * t⁻¹ ∉ K`. -/
theorem mul_mul_mul_inv_notMem_of_notMem {K : Subgroup G} {σ u s t : G} (hσ : σ ∉ K)
    (hu : u ∈ K) (hs : s ∈ K) (ht : t ∈ K) : σ * u * s * t⁻¹ ∉ K := by
  rwa [K.mul_mem_cancel_right (K.inv_mem ht), K.mul_mem_cancel_right hs, K.mul_mem_cancel_right hu]

end Subgroup
