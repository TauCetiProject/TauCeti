/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Perspective.Closed

/-!
# Checks: closed perspectives of the norm and of its square

On a real normed space, the closed perspective of `x ↦ ‖x‖` is `‖x‖` for `t ≥ 0` and `⊤` for `t < 0`
(`perspective_norm`). The closed perspective of `x ↦ ‖x‖ ^ 2` is `‖x‖ ^ 2 / t` for `t > 0`; at
`t = 0` it is `0` where `‖x‖ = 0` and `⊤` elsewhere, and it is `⊤` for `t < 0`
(`perspective_sq_norm`). In particular its value at `(x, 0)` with `x ≠ 0` is not `0`, the value that
the convention `0 * ‖x / 0‖ ^ 2 = 0` would give.
-/

public section

namespace TauCeti.Examples.Perspective

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The closed perspective of the norm: `‖x‖` for `t ≥ 0` and `⊤` for `t < 0`. -/
theorem perspective_norm [NormedSpace ℝ E] (x : E) (t : ℝ) :
    perspective (fun x : E ↦ (‖x‖ : EReal)) (x, t) = if 0 ≤ t then (‖x‖ : EReal) else ⊤ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [perspective_of_neg _ x ht, ite_eq_right ht.not_ge]
  · simp
  · rw [perspective_of_pos _ x ht, ite_eq_left ht.le, ← EReal.coe_mul, norm_smul, norm_inv,
      Real.norm_of_nonneg ht.le, mul_inv_cancel_left₀ ht.ne']

/-- The closed perspective of the squared norm: `‖x‖ ^ 2 / t` for `t > 0`, `0` at the points
`(x, 0)` with `‖x‖ = 0`, and `⊤` elsewhere. -/
theorem perspective_sq_norm [NormedSpace ℝ E] (x : E) (t : ℝ) [Decidable (‖x‖ = 0)] :
    perspective (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) (x, t) =
      if 0 < t then ((‖x‖ ^ 2 / t : ℝ) : EReal) else if t = 0 ∧ ‖x‖ = 0 then 0 else ⊤ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [perspective_of_neg _ x ht, ht.not_gt, ht.ne]
  · rw [perspective_zero_right, recessionFunction_sq_norm]
    simp
  · rw [perspective_of_pos _ x ht, ite_eq_left ht, ← EReal.coe_mul, norm_smul, norm_inv,
      Real.norm_of_nonneg ht.le]
    congr 1
    field_simp

end TauCeti.Examples.Perspective
