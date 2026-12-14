/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Group

/-!
# Testing coset membership after translation by a normalizer

Right translation by a normalizer element sends a left coset to a left coset of the same
subgroup. This gives a membership test for the intersection of two translated cosets.
-/

public section

open scoped Pointwise

namespace Subgroup

/-- On the coset `aJ`, testing whether `d⁻¹ x k` belongs to `a'J` is independent of `x`,
provided `k` normalizes `J`. The criterion is `a⁻¹ d a' ∈ kJ`. -/
theorem inv_mul_mul_mem_leftCoset_iff {B : Type*} [Group B] (J : Subgroup B) {k a a' d x : B}
    (hk : k ∈ Subgroup.normalizer (J : Set B)) (hx : x ∈ a • (J : Set B)) :
    d⁻¹ * x * k ∈ a' • (J : Set B) ↔ a⁻¹ * d * a' ∈ k • (J : Set B) := by
  have hy : k⁻¹ * (a⁻¹ * x) * k ∈ J :=
    (Subgroup.mem_normalizer_iff''.mp hk _).mp ((mem_leftCoset_iff a).mp hx)
  simp only [mem_leftCoset_iff, SetLike.mem_coe]
  calc
    _ ↔ (k⁻¹ * (a⁻¹ * d * a'))⁻¹ * (k⁻¹ * (a⁻¹ * x) * k) ∈ J := by group
    _ ↔ _ := (J.mul_mem_cancel_right hy).trans J.inv_mem_iff

end Subgroup
