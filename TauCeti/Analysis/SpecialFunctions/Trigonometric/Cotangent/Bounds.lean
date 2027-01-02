/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic

/-!
# Bounds for the real cotangent

On `(0, π]` the cotangent is less than `1/x` (`Real.cot_lt_inv`): on `(0, π/2)` this is Mathlib's
`x < tan x` (`Real.lt_tan`), and on `[π/2, π]` the cotangent is not positive.

On `(0, π/2]` the cotangent is at least `1/x - x/2` (`Real.inv_sub_div_two_le_cot`): the first
two terms of its Laurent expansion `1/x - x/3 - ⋯` at `0`, with the second weakened. It follows
from `cos x ≥ 1 - x²/2` and `0 < sin x ≤ x` when `x² ≤ 2`, and from `cot x ≥ 0` otherwise. Summed
over the half angles of the Chebyshev points, it bounds their Lebesgue function at `1` from below
by a multiple of `log n`, while `Real.cot_lt_inv` bounds it from above by a multiple of
`log n` plus a constant.

The non-strict bound `cot x ≤ 1/x` holds on `[0, π]` (`Real.cot_le_inv`), and the first two terms
of the expansion are an upper bound on `(-π, π)`: `x cot x ≤ 1 - x²/3`
(`Real.mul_cot_le_one_sub_sq_div_three`), because `(1 - x²/3) sin x - x cos x` increases on
`[0, π]`. At a cut radius `π δ / 2`, the first gives `(2 / π) cot (π δ / 2) ≤ 4 / (π² δ)`
(`Real.two_div_pi_mul_cot_le`). These bound the cut integrals of squared and fourth
powers of cosecant, such as those in the weighted Hilbert inequality.

For `|x| ≤ π/2` the non-strict bound holds in absolute value, `|cot x| ≤ |x|⁻¹`
(`Real.abs_cot_le_inv_abs`), since both sides are even and `cot` is nonnegative on `[0, π/2]`.
The bound `Real.abs_cot_le_inv_abs` sharpens `Real.abs_cot_pi_mul_le` (`|cot (π t)| ≤ (2|t|)⁻¹`
for `|t| ≤ 1/2`, deduced via `2 ≤ π`), which was adapted from the closed Tau Ceti PR #62527 by
bjbraams (<https://github.com/TauCetiProject/TauCeti/pull/62527>). Combining `Real.cot_le_inv`
with `Real.inv_sub_div_two_le_cot` shows that `cot x` lies within `|x|/2` of `x⁻¹` for
`|x| ≤ π/2` (`Real.abs_cot_sub_inv_le`), and at `x = π t` with `|t| ≤ 1/2` this yields
`|cot (π t) - (π t)⁻¹| ≤ π/4` (`Real.abs_cot_pi_mul_sub_inv_le`).
-/

public section

open Set

namespace Real

/-- On `(0, π]`, the cotangent is less than `1/x`. At `π` the cotangent takes the junk value
`cos π / sin π = 0`. -/
theorem cot_lt_inv {x : ℝ} (hx₀ : 0 < x) (hx : x ≤ π) : cot x < x⁻¹ := by
  rcases lt_or_ge x (π / 2) with hx2 | hx2
  · rw [← tan_inv_eq_cot]
    exact inv_strictAnti₀ hx₀ (lt_tan hx₀ hx2)
  · -- Here `cos x ≤ 0 ≤ sin x`, so `cot x ≤ 0 < 1/x`.
    rw [cot_eq_cos_div_sin]
    exact (div_nonpos_of_nonpos_of_nonneg (cos_nonpos_of_pi_div_two_le_of_le hx2
      (by linarith [pi_pos])) (sin_nonneg_of_nonneg_of_le_pi hx₀.le hx)).trans_lt
      (inv_pos.2 hx₀)

/-- On `[0, π]`, the cotangent is at most `1/x`. At the endpoints both sides take their junk
values, `cot 0 = 0⁻¹ = 0` and `cot π = 0`. -/
theorem cot_le_inv {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ π) : cot x ≤ x⁻¹ := by
  rcases hx₀.eq_or_lt with rfl | hx₀
  · simp [cot_eq_cos_div_sin]
  exact (cot_lt_inv hx₀ hx).le

/-- On `(0, π/2]`, the cotangent is at least `1/x - x/2`. -/
theorem inv_sub_div_two_le_cot {x : ℝ} (hx₀ : 0 < x) (hx : x ≤ π / 2) : x⁻¹ - x / 2 ≤ cot x := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ (by linarith [pi_pos])
  rw [cot_eq_cos_div_sin, le_div_iff₀ hsin]
  rcases le_total (x ^ 2) 2 with hx2 | hx2
  · -- Here `1 - x²/2 ≥ 0`, so `(1/x - x/2) sin x = (1 - x²/2) (sin x / x) ≤ 1 - x²/2 ≤ cos x`.
    have hsx : sin x ≤ x := sin_le hx₀.le
    calc (x⁻¹ - x / 2) * sin x = (1 - x ^ 2 / 2) * (sin x / x) := by field_simp
      _ ≤ (1 - x ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hx₀).2 hsx) (by linarith)
      _ ≤ cos x := by rw [mul_one]; exact one_sub_sq_div_two_le_cos
  · -- Here `1/x - x/2 ≤ 0 ≤ cos x`.
    have hneg : x⁻¹ - x / 2 ≤ 0 := by
      rw [sub_nonpos, inv_le_iff_one_le_mul₀ hx₀]
      nlinarith
    exact (mul_nonpos_of_nonpos_of_nonneg hneg hsin.le).trans
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx⟩)

/-- For `|x| ≤ π/2`, the cotangent is at most `1/x` in absolute value. At `x = 0` both sides
are `0`. -/
theorem abs_cot_le_inv_abs {x : ℝ} (hx : |x| ≤ π / 2) : |cot x| ≤ |x|⁻¹ := by
  -- Both sides are even in `x`.
  wlog hx₀ : 0 ≤ x generalizing x
  · simpa only [cot_neg, abs_neg] using this (x := -x) (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hx₀] at hx ⊢
  have hxπ : x ≤ π := by linarith [pi_pos]
  have hcot : 0 ≤ cot x := by
    rw [cot_eq_cos_div_sin]
    exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx⟩)
      (sin_nonneg_of_nonneg_of_le_pi hx₀ hxπ)
  rw [abs_of_nonneg hcot]
  exact cot_le_inv hx₀ hxπ

/-- For `|x| ≤ π/2`, `cot x` is within `|x|/2` of `1/x`. At `x = 0` both sides are `0`. -/
theorem abs_cot_sub_inv_le {x : ℝ} (hx : |x| ≤ π / 2) : |cot x - x⁻¹| ≤ |x| / 2 := by
  wlog hx₀ : 0 ≤ x generalizing x
  · have h := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rwa [cot_neg, inv_neg, neg_sub_neg, abs_sub_comm, abs_neg] at h
  rw [abs_of_nonneg hx₀] at hx ⊢
  rcases hx₀.eq_or_lt with rfl | hxpos
  · simp [cot_eq_cos_div_sin]
  have hle : cot x ≤ x⁻¹ := cot_le_inv hx₀ (by linarith [pi_pos])
  have hge : x⁻¹ - x / 2 ≤ cot x := inv_sub_div_two_le_cot hxpos hx
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- For `|t| ≤ 1/2`, `|cot (π * t)| ≤ (2 * |t|)⁻¹`, since `|cot (π * t)| ≤ (π * |t|)⁻¹` and
`2 ≤ π`. At `t = 0` both sides are `0`. -/
theorem abs_cot_pi_mul_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |cot (π * t)| ≤ (2 * |t|)⁻¹ := by
  have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos pi_pos]
  refine (abs_cot_le_inv_abs (by rw [habs]; nlinarith [pi_pos])).trans ?_
  rw [habs, mul_inv, mul_inv]
  gcongr
  exact two_le_pi

/-- For `|t| ≤ 1/2`, `cot (π * t)` is within `π / 4` of `(π * t)⁻¹`. At `t = 0` both sides are
`0`. -/
theorem abs_cot_pi_mul_sub_inv_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |cot (π * t) - (π * t)⁻¹| ≤ π / 4 := by
  have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos pi_pos]
  refine (abs_cot_sub_inv_le (by rw [habs]; nlinarith [pi_pos])).trans ?_
  rw [habs]
  nlinarith [pi_pos]

/-- At a cut radius `π δ / 2` with `0 < δ ≤ 2`, the cotangent bound `cot y ≤ 1 / y` gives
`(2 / π) cot (π δ / 2) ≤ 4 / (π² δ)`. -/
theorem two_div_pi_mul_cot_le {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ 2) :
    2 / π * cot (π * δ / 2) ≤ 4 / (π ^ 2 * δ) := by
  have hcot := cot_le_inv (by positivity : 0 ≤ π * δ / 2) (by nlinarith [pi_pos])
  calc
    _ ≤ 2 / π * (π * δ / 2)⁻¹ := by gcongr
    _ = _ := by field_simp; ring

/-- The function `(1 - t²/3) sin t - t cos t` has derivative `t (sin t - t cos t) / 3`. -/
private theorem hasDerivAt_one_sub_sq_div_three_mul_sin_sub_mul_cos (t : ℝ) :
    HasDerivAt (fun t ↦ (1 - t ^ 2 / 3) * sin t - t * cos t) (t / 3 * (sin t - t * cos t)) t := by
  have h := ((((hasDerivAt_pow 2 t).div_const 3).const_sub 1).mul (hasDerivAt_sin t)).sub
    ((hasDerivAt_id t).mul (hasDerivAt_cos t))
  convert h using 1
  · ext y
    simp only [Pi.sub_apply, Pi.mul_apply, id]
  · norm_num
    ring

/-- On `(-π, π)`, `x cot x` is at most `1 - x²/3`, the first two terms of its Taylor expansion
at `0`. At `x = 0` the left side is `0`, since `cot 0 = 0` by totalized division. -/
theorem mul_cot_le_one_sub_sq_div_three {x : ℝ} (hx : |x| < π) : x * cot x ≤ 1 - x ^ 2 / 3 := by
  wlog hx₀ : 0 < x generalizing x
  · rcases (not_lt.mp hx₀).eq_or_lt with rfl | hneg
    · simp
    have h := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rwa [cot_neg, neg_mul_neg, neg_sq] at h
  have hxπ : x < π := (abs_lt.mp hx).2
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ hxπ
  -- `(1 - t²/3) sin t - t cos t` vanishes at `0` and increases on `[0, π]`.
  have hmono : MonotoneOn (fun t ↦ (1 - t ^ 2 / 3) * sin t - t * cos t) (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
      (fun t _ ↦ (hasDerivAt_one_sub_sq_div_three_mul_sin_sub_mul_cos t).continuousAt
        |>.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_one_sub_sq_div_three_mul_sin_sub_mul_cos t).differentiableAt
        |>.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_one_sub_sq_div_three_mul_sin_sub_mul_cos t).deriv]
    have h := cot_le_inv ht.1.le ht.2.le
    rw [cot_eq_cos_div_sin, div_le_iff₀ (sin_pos_of_pos_of_lt_pi ht.1 ht.2), inv_mul_eq_div,
      le_div_iff₀ ht.1] at h
    exact mul_nonneg (by linarith [ht.1]) (by linarith)
  have h := hmono ⟨le_rfl, pi_pos.le⟩ ⟨hx₀.le, hxπ.le⟩ hx₀.le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    sin_zero, mul_zero, zero_mul] at h
  rw [cot_eq_cos_div_sin, mul_div_assoc', div_le_iff₀ hsin]
  linarith

end Real
