/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Fixed points in a convex set of maps that do not increase the norm

A nonempty complete convex subset `K` of a real inner product space has exactly one point of
smallest norm. So a self-map of `K` that does not increase the norm, for instance a linear isometry
preserving `K`, fixes this point. No continuity is assumed.

Convexity is needed: `x ↦ -x` has no fixed point in the unit sphere. So is completeness: on the
half-open interval `(0, 1]` in `ℝ`, `x ↦ x / 2` has none.

## Main results

* `Convex.exists_mem_apply_eq_self_of_norm_le`: the fixed point.
-/

public section

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F}

/-- A self-map of a nonempty complete convex subset `K` of a real inner product space that does not
increase the norm has a fixed point in `K`, namely the point of `K` of smallest norm. -/
theorem Convex.exists_mem_apply_eq_self_of_norm_le (hK : Convex ℝ K) (hne : K.Nonempty)
    (hc : IsComplete K) {f : F → F} (hf : Set.MapsTo f K K) (hn : ∀ x ∈ K, ‖f x‖ ≤ ‖x‖) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hK 0
  refine ⟨v, hv, ?_⟩
  -- `⟪v, f v - v⟫ ≥ 0`, so `‖f v - v‖ ^ 2 ≤ ‖f v‖ ^ 2 - ‖v‖ ^ 2 ≤ 0`.
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hv).1 hmin (f v) (hf hv)
  rw [zero_sub, inner_neg_left, neg_nonpos] at h
  have h1 := norm_add_sq_real v (f v - v)
  rw [add_sub_cancel] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hn v hv) 2
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  nlinarith [sq_nonneg ‖f v - v‖]
