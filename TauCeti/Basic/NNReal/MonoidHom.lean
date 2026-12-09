/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.NNReal.Defs

/-!
# Homomorphisms to `ℝ≥0` bounded on a subgroup

A homomorphism from a group to `ℝ≥0` that is bounded on a subgroup is trivial there
(`MonoidHom.eq_one_of_mem_of_forall_le`): a value `> 1` has unbounded powers, and a value `< 1`
is the inverse of the value at the inverse element.
-/

public section

open scoped NNReal

/-- A homomorphism `f : H →* ℝ≥0` that is bounded on a subgroup `K` is `1` on `K`: a value
`f k > 1` would have the unbounded powers `f (k ^ n)`, and `f k * f k⁻¹ = 1`. -/
theorem MonoidHom.eq_one_of_mem_of_forall_le {H : Type*} [Group H] (f : H →* ℝ≥0)
    {K : Subgroup H} {M : ℝ≥0} (hM : ∀ k ∈ K, f k ≤ M) {k : H} (hk : k ∈ K) : f k = 1 := by
  have h_le (x : H) (hx : x ∈ K) : f x ≤ 1 := by
    by_contra! h_gt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h_gt
    exact (hM _ (pow_mem hx n)).not_gt (by rwa [map_pow])
  refine le_antisymm (h_le k hk) ?_
  calc 1 = f k * f k⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ f k * 1 := by gcongr; exact h_le _ (inv_mem hk)
    _ = f k := mul_one _
