/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Clockwise rotation into the principal cut plane

Clockwise rotation `w ↦ exp (-t I) * w` by a small angle `t > 0` tends to the identity as
`t → 0+` (`Complex.tendsto_exp_neg_mul_I_mul_nhdsGT_zero`), and it moves a point `w > 0` of the
positive real axis into the open lower half-plane (`Complex.eventually_im_exp_neg_mul_I_mul_neg`).
Consequently, every point is eventually rotated into the principal cut plane
`{z | 1 - z ∈ Complex.slitPlane}`: a point off the cut `[1, ∞)` stays there by openness, and a
point of the cut leaves the real axis
(`Complex.eventually_one_sub_exp_neg_mul_I_mul_mem_slitPlane`). Functions with a branch cut along
`[1, ∞)` whose values on the cut are their limits from the lower half-plane, such as the principal
polylogarithms, are therefore limits of their values on the cut plane along this rotation.
-/

public section

open Filter Topology

namespace Complex

/-- Clockwise rotation `w ↦ exp (-t I) * w` tends to the identity as `t → 0+`. -/
theorem tendsto_exp_neg_mul_I_mul_nhdsGT_zero (w : ℂ) :
    Tendsto (fun t : ℝ ↦ exp (-(t * I)) * w) (𝓝[>] 0) (𝓝 w) := by
  have hcont : Continuous fun t : ℝ ↦ exp (-(t * I)) * w := by fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)

/-- Clockwise rotation `w ↦ exp (-t I) * w` by a small angle `t > 0` moves a point `w` of the
open positive real axis into the open lower half-plane. -/
theorem eventually_im_exp_neg_mul_I_mul_neg {w : ℂ} (him : w.im = 0) (hre : 0 < w.re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (exp (-(t * I)) * w).im < 0 := by
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have h : (exp (-(t * I)) * w).im = -(Real.sin t * w.re) := by
    simp [mul_im, exp_re, exp_im, him]
  rw [h]
  nlinarith

/-- Clockwise rotation `w ↦ exp (-t I) * w` by a small angle `t > 0` eventually moves every point
`w` into the principal cut plane `{z | 1 - z ∈ slitPlane}`. -/
theorem eventually_one_sub_exp_neg_mul_I_mul_mem_slitPlane (w : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 - exp (-(t * I)) * w ∈ slitPlane := by
  by_cases hw : 1 - w ∈ slitPlane
  · exact ((tendsto_exp_neg_mul_I_mul_nhdsGT_zero w).const_sub 1).eventually
      (isOpen_slitPlane.mem_nhds hw)
  have hw' : w.im = 0 ∧ 1 ≤ w.re := by
    simp only [mem_slitPlane_iff, sub_re, one_re, sub_im, one_im, not_or, not_lt, not_not] at hw
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  filter_upwards [eventually_im_exp_neg_mul_I_mul_neg hw'.1 (by linarith [hw'.2])] with t ht
  refine mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [sub_im, one_im, zero_sub, neg_ne_zero]
  exact ht.ne

end Complex
