/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The difference of the norms of `x + y` and `x - y`

By the polarization identity `4 re ⟪x, y⟫ = ‖x + y‖² - ‖x - y‖²`, two vectors `x` and `y` are
orthogonal over `ℝ` exactly when `‖x + y‖ = ‖x - y‖`. This file gives a quantitative form of one
direction: if `re ⟪x, y⟫` is small compared with `‖x + y‖²`, then `‖x + y‖` and `‖x - y‖` are close.

## Main results

* `TauCeti.abs_norm_add_sub_norm_sub_le`: if `|re ⟪x, y⟫| ≤ c ‖x + y‖²`, then
  `|‖x + y‖ - ‖x - y‖| ≤ 4 c ‖x + y‖`.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Almost orthogonal vectors have almost equal diagonals**: if `|re ⟪x, y⟫| ≤ c ‖x + y‖²`, the
norms of `x + y` and `x - y` differ by at most `4 c ‖x + y‖`. -/
theorem abs_norm_add_sub_norm_sub_le {x y : E} {c : ℝ}
    (h : |RCLike.re (inner 𝕜 x y)| ≤ c * ‖x + y‖ ^ 2) :
    |‖x + y‖ - ‖x - y‖| ≤ 4 * c * ‖x + y‖ := by
  rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four] at h
  set p := ‖x + y‖
  set q := ‖x - y‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hmul : |p - q| * (p + q) ≤ 4 * c * p ^ 2 := by
    rw [← abs_of_nonneg (add_nonneg hp hq), ← abs_mul]
    rw [abs_div, abs_of_pos (four_pos (α := ℝ)), div_le_iff₀ four_pos] at h
    calc |(p - q) * (p + q)| = |p * p - q * q| := by ring_nf
      _ ≤ _ := h.trans_eq (by ring)
  rcases hp.eq_or_lt' with hp0 | hp0
  · have hq0 : q = 0 := by
      simp only [hp0, zero_sub, abs_neg, abs_of_nonneg hq, zero_add] at hmul
      nlinarith
    simp [hp0, hq0]
  · refine le_of_mul_le_mul_right ?_ hp0
    calc |p - q| * p ≤ |p - q| * (p + q) := by gcongr; exact le_add_of_nonneg_right hq
      _ ≤ 4 * c * p * p := hmul.trans_eq (by ring)

end TauCeti
