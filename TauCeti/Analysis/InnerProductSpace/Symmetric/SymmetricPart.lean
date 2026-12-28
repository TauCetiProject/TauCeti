/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Operators whose symmetric part is a multiple of the identity

The symmetric part of an operator `T` on a real inner product space is a multiple `c • id` of the
identity when `⟪T x, y⟫ + ⟪x, T y⟫ = 2 c ⟪x, y⟫` for all `x` and `y`. The factor `c` is then
determined by any unit vector.

## Main result

* `TauCeti.eq_inner_of_inner_add_inner`: `c = ⟪T e, e⟫` for a unit vector `e`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- If `⟪T e, e⟫ + ⟪e, T e⟫ = 2 c ⟪e, e⟫` for a unit vector `e` of a real inner product space, then
`c = ⟪T e, e⟫`. The hypothesis holds when the symmetric part of `T` is `c • id`. -/
theorem eq_inner_of_inner_add_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E → E} {c : ℝ} {e : E} (he : ‖e‖ = 1)
    (h : ⟪T e, e⟫_ℝ + ⟪e, T e⟫_ℝ = 2 * c * ⟪e, e⟫_ℝ) : c = ⟪T e, e⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, he, real_inner_comm (T e) e] at h
  linarith

end TauCeti
