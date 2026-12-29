/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Complex sectors in logarithmic coordinates

The exponential maps horizontal strips to sectors. These bounds locate the part outside a
sector and control the real part of a product inside it, as needed for exponential decay on
contours. In the reverse direction, the negative principal logarithm sends a right semicircle
of radius less than one into a sector whose angle depends on the radius.
-/

public section

open scoped Real

namespace Complex

/-- In logarithmic coordinates the strip `θ ≤ y ≤ 2 π - θ` lies outside the open sector of
half-angle `θ`. -/
theorem le_abs_arg_exp {θ y : ℝ} (hy : y ∈ Set.Icc θ (2 * π - θ)) (x : ℝ) :
    θ ≤ |(exp (x + y * I)).arg| := by
  rcases le_or_gt θ 0 with hθ | hθ
  · exact hθ.trans (abs_nonneg _)
  rw [exp_add, ← ofReal_exp]
  rcases le_or_gt y π with h | h
  · rw [abs_arg_ofReal_mul_exp_mul_I (Real.exp_pos x) (abs_le.2 ⟨by linarith [hy.1], h⟩)]
    exact hy.1.trans (le_abs_self y)
  · have hper : exp (y * I) = exp ((y - 2 * π : ℝ) * I) := by
      rw [← exp_mul_I_periodic.sub_eq]
      push_cast
      rfl
    rw [hper, abs_arg_ofReal_mul_exp_mul_I (Real.exp_pos x)
      (abs_le.2 ⟨by linarith, by linarith [hy.2]⟩)]
    exact (by linarith [hy.2] : θ ≤ -(y - 2 * π)).trans (neg_le_abs _)

/-- If `|arg z| ≤ π / 2 - θ`, then `z w` lies in the closed right half-plane for `w` in the closed
sector of half-angle `θ`. -/
theorem re_mul_exp_nonneg {θ y : ℝ} {z : ℂ} (hz : |z.arg| ≤ π / 2 - θ) (hy : |y| ≤ θ)
    (x : ℝ) : 0 ≤ (z * exp (x + y * I)).re := by
  have hsum := abs_le.1 ((abs_add_le z.arg y).trans (add_le_add hz hy))
  rw [exp_add, ← ofReal_exp, mul_left_comm, re_ofReal_mul, re_mul_exp_ofReal_mul_I_eq_norm_mul_cos]
  exact mul_nonneg (Real.exp_pos x).le (mul_nonneg (norm_nonneg z)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hsum.1], by linarith [hsum.2]⟩))

/-- For `Re w ≥ 0` on the circle `‖w‖ = exp (-π L)`, the point `-log w` lies in the sector of
half-angle `π / 2 - arctan (2 L)`. -/
theorem abs_arg_neg_log_le {L : ℝ} (hL : 0 < L) {w : ℂ} (hw : ‖w‖ = Real.exp (-(π * L)))
    (hre : 0 ≤ w.re) : |(-log w).arg| ≤ π / 2 - Real.arctan (2 * L) := by
  have hre' : (-log w).re = π * L := by
    rw [neg_re, log_re, hw, Real.log_exp, neg_neg]
  have him : |(-log w).im| ≤ π / 2 := by
    rw [neg_im, log_im, abs_neg]
    exact abs_arg_le_pi_div_two_iff.2 hre
  have hpos : 0 < (-log w).re := by
    rw [hre']
    positivity
  rw [← Real.arctan_inv_of_pos (by positivity), arg_eq_arctan_of_re_pos hpos, hre']
  have hq : |(-log w).im / (π * L)| ≤ (2 * L)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < π * L), div_le_iff₀ (by positivity)]
    calc |(-log w).im| ≤ π / 2 := him
      _ = (2 * L)⁻¹ * (π * L) := by field_simp
  rw [abs_le] at hq ⊢
  rw [← Real.arctan_neg]
  exact ⟨Real.arctan_strictMono.monotone hq.1, Real.arctan_strictMono.monotone hq.2⟩

end Complex
