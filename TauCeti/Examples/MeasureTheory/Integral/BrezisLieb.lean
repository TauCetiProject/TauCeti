/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Integral.BrezisLieb

/-!
# The bound in the Brezis–Lieb lemma is needed

`TauCeti.tendsto_integral_abs_norm_rpow_sub_sub` assumes that the sequence is bounded in `Lᵖ`. On
`(0, 1)` with `p = 2`, the functions `f n = 1 + n 1_{(0, 1/n)}` converge to `1` at every point, but
`|f n| ^ 2 - |f n - 1| ^ 2 - 1 = 2 n 1_{(0, 1/n)}`, whose integral is `2` for every `n ≥ 1`. So the
conclusion fails for this sequence, whose `L²` norms are unbounded.
-/

open MeasureTheory Filter Topology Set

example :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ 1 + (Ioo 0 (n : ℝ)⁻¹).indicator (fun _ ↦ (n : ℝ)) x) atTop (𝓝 1)) ∧
    ¬ Tendsto (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1,
      |‖1 + (Ioo 0 (n : ℝ)⁻¹).indicator (fun _ ↦ (n : ℝ)) x‖ ^ (2 : ℝ) -
        ‖1 + (Ioo 0 (n : ℝ)⁻¹).indicator (fun _ ↦ (n : ℝ)) x - 1‖ ^ (2 : ℝ) -
        ‖(1 : ℝ)‖ ^ (2 : ℝ)|) atTop (𝓝 0) := by
  refine ⟨fun x hx ↦ tendsto_const_nhds.congr' ?_, fun h ↦ ?_⟩
  · -- Once `1 / n < x`, the indicator vanishes at `x`.
    filter_upwards [(tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hx.1)] with n hn
    simp [indicator_of_notMem (fun h : x ∈ Ioo 0 (n : ℝ)⁻¹ ↦ (h.2.trans hn).false)]
  -- For `n ≥ 1` the integrand is `2 n 1_{(0, 1/n)}`, with integral `2`.
  have h2 : ∀ᶠ n : ℕ in atTop, ∫ x in Ioo (0 : ℝ) 1,
      |‖1 + (Ioo 0 (n : ℝ)⁻¹).indicator (fun _ ↦ (n : ℝ)) x‖ ^ (2 : ℝ) -
        ‖1 + (Ioo 0 (n : ℝ)⁻¹).indicator (fun _ ↦ (n : ℝ)) x - 1‖ ^ (2 : ℝ) -
        ‖(1 : ℝ)‖ ^ (2 : ℝ)| = 2 := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by positivity
    have h1 : (n : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
    have key (x : ℝ) : |‖1 + (Ioo 0 (n : ℝ)⁻¹).indicator (fun _ ↦ (n : ℝ)) x‖ ^ (2 : ℝ) -
        ‖1 + (Ioo 0 (n : ℝ)⁻¹).indicator (fun _ ↦ (n : ℝ)) x - 1‖ ^ (2 : ℝ) -
        ‖(1 : ℝ)‖ ^ (2 : ℝ)| = (Ioo 0 (n : ℝ)⁻¹).indicator (fun _ ↦ 2 * (n : ℝ)) x := by
      by_cases hx : x ∈ Ioo 0 (n : ℝ)⁻¹
      · simp only [indicator_of_mem hx, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [abs_of_nonneg (by nlinarith)]
        ring
      · simp [indicator_of_notMem hx]
    simp_rw [key]
    rw [integral_indicator_const _ measurableSet_Ioo, measureReal_restrict_apply measurableSet_Ioo,
      Ioo_inter_Ioo, max_self, min_eq_left h1, Real.volume_real_Ioo_of_le (by positivity),
      smul_eq_mul, sub_zero, inv_mul_eq_iff_eq_mul₀ hn'.ne']
    ring
  have := tendsto_nhds_unique (h.congr' h2) tendsto_const_nhds
  norm_num at this
