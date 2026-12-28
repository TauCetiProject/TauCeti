/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Perspective.Closed
import Mathlib.Tactic.Module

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

/-- The recession function of the squared norm is `0` where the norm vanishes and `⊤` elsewhere. -/
theorem recessionFunction_sq_norm [NormedSpace ℝ E] (d : E) [Decidable (‖d‖ = 0)] :
    recessionFunction (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) d = if ‖d‖ = 0 then 0 else ⊤ := by
  split_ifs with hd
  · refine le_antisymm (recessionFunction_le_coe_iff (r := 0).2 fun x ↦ ?_) ?_
    · have h : ‖x + d‖ ≤ ‖x‖ := by simpa [hd] using norm_add_le x d
      rw [EReal.coe_zero, add_zero]
      exact EReal.coe_le_coe (pow_le_pow_left₀ (norm_nonneg _) h 2)
    · have h := sub_le_recessionFunction (f := fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal))
        (x := 0) (EReal.coe_ne_top _) d
      rwa [zero_add, hd, norm_zero, ← EReal.coe_sub, sub_self, EReal.coe_zero] at h
  · -- The increment from `s • d` to `s • d + d` is `(2 * s + 1) * ‖d‖ ^ 2`.
    refine (EReal.eq_top_iff_forall_lt _).2 fun a ↦ ?_
    have hd2 : 0 < ‖d‖ ^ 2 := by positivity
    set s := |a| / ‖d‖ ^ 2
    have hs : 0 ≤ s := by positivity
    have hsa : s * ‖d‖ ^ 2 = |a| := div_mul_cancel₀ _ hd2.ne'
    have hnorm : ‖s • d + d‖ = (s + 1) * ‖d‖ := by
      have h : s • d + d = (s + 1) • d := by module
      rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine lt_of_lt_of_le ?_ (sub_le_recessionFunction
      (f := fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) (x := s • d) (EReal.coe_ne_top _) d)
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, hnorm, norm_smul, Real.norm_of_nonneg hs]
    nlinarith [le_abs_self a, abs_nonneg a]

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
