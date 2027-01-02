/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Normed.Group.RelativeApproximation

/-!
# Cauchy–Schwarz with a relative norm bound

A linear bound on the norm of a residual gives a quadratic bound on its pairing with the step.

In particular, if `y` is within `δ ‖s‖` of `s`, then `⟪y, s⟫ ≥ (1 - δ) ‖s‖²` and
`‖y‖ ≤ (1 + δ) ‖s‖`. If moreover `s ≠ 0` and `δ < 1`, then `⟪y, s⟫ > 0`, the ratios
`m = ⟪y, s⟫ / ‖s‖²` and `M = ‖y‖² / ⟪y, s⟫` are close to `1` when `δ` is small, and
`M - log m - 1 ≤ δ (4 + δ) / (1 - δ)`
(`TauCeti.norm_sq_div_inner_sub_log_sub_one_le`). For a quasi-Newton step `s` with gradient change
`y`, `M - log m - 1` is the term by which the BFGS update can increase `trace B - log (det B)`
(Nocedal–Wright, (6.50)), and this bound is the estimate (6.56)–(6.58) in their proof that BFGS
converges superlinearly.

Conversely, for any pair with positive inner product, `Φ = M - log m - 1` is nonnegative
(`TauCeti.norm_sq_div_inner_sub_log_sub_one_nonneg`) and controls the relative distance by
`‖y - s‖ ≤ √Φ (3 + 2 √Φ) ‖s‖` (`TauCeti.norm_sub_le_sqrt_mul_of_inner_pos`).

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, proof of
  Theorem 6.6, pp. 158–160.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

/-- If `‖a‖ ≤ c * ‖q‖`, then Cauchy–Schwarz bounds the pairing by `c * ‖q‖²`. -/
theorem norm_inner_le_mul_norm_sq_of_norm_le {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {a q : E} {c : ℝ}
    (h : ‖a‖ ≤ c * ‖q‖) : ‖inner 𝕜 a q‖ ≤ c * ‖q‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (norm_inner_le_norm a q).trans (mul_le_mul_of_nonneg_right h (norm_nonneg q))

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s y : E} {δ : ℝ}

/-- If `‖y - s‖ ≤ δ * ‖s‖`, then `⟪y, s⟫ ≥ (1 - δ) * ‖s‖²`. -/
theorem mul_norm_sq_le_inner_of_norm_sub_le (h : ‖y - s‖ ≤ δ * ‖s‖) :
    (1 - δ) * ‖s‖ ^ 2 ≤ ⟪y, s⟫ := by
  have h1 := neg_le_of_abs_le (norm_inner_le_mul_norm_sq_of_norm_le (𝕜 := ℝ) h)
  have h2 : ⟪y, s⟫ = ‖s‖ ^ 2 + ⟪y - s, s⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [h2]
  linarith

/-- **The curvature term of a nearly secant pair.** If `y` is within `δ ‖s‖` of `s ≠ 0`, with
`δ < 1`, then the ratios `M = ‖y‖² / ⟪y, s⟫` and `m = ⟪y, s⟫ / ‖s‖²` satisfy
`M - log m - 1 ≤ δ (4 + δ) / (1 - δ)`: indeed `m ≥ 1 - δ` and `M ≤ (1 + δ)² / (1 - δ)`. -/
theorem norm_sq_div_inner_sub_log_sub_one_le (hs : s ≠ 0) (hδ : δ < 1)
    (h : ‖y - s‖ ≤ δ * ‖s‖) :
    ‖y‖ ^ 2 / ⟪y, s⟫ - Real.log (⟪y, s⟫ / ‖s‖ ^ 2) - 1 ≤ δ * (4 + δ) / (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hinner := mul_norm_sq_le_inner_of_norm_sub_le h
  have hpos : 0 < ⟪y, s⟫ := lt_of_lt_of_le (by positivity) hinner
  -- `M ≤ (1 + δ)² / (1 - δ)`, from `‖y‖ ≤ (1 + δ) ‖s‖`.
  have hy := (one_sub_mul_norm_le_and_norm_le_one_add_mul_norm h).2
  have hM : ‖y‖ ^ 2 / ⟪y, s⟫ ≤ (1 + δ) ^ 2 / (1 - δ) := by
    rw [div_le_div_iff₀ hpos h1δ]
    have hy2 : ‖y‖ ^ 2 ≤ (1 + δ) ^ 2 * ‖s‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    nlinarith [mul_le_mul_of_nonneg_left hinner (sq_nonneg (1 + δ))]
  -- `log m ≥ log (1 - δ) ≥ 1 - (1 - δ)⁻¹`.
  have hm : 1 - δ ≤ ⟪y, s⟫ / ‖s‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact hinner
  have hlog := (Real.one_sub_inv_le_log_of_pos h1δ).trans (Real.log_le_log h1δ hm)
  have hid : (1 + δ) ^ 2 / (1 - δ) - (1 - (1 - δ)⁻¹) - 1 = δ * (4 + δ) / (1 - δ) := by
    field_simp
    ring
  linarith

end Real

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {b s : E}

/-- The ratios `q = ⟪b, s⟫ / ‖s‖²` and `w = ‖b‖² / ⟪b, s⟫` of a pair with `⟪b, s⟫ > 0`: `q` is
positive and `q ≤ w`, by the Cauchy-Schwarz inequality. -/
private theorem inner_div_pos_and_le (h : 0 < ⟪b, s⟫) :
    0 < ⟪b, s⟫ / ‖s‖ ^ 2 ∧ ⟪b, s⟫ / ‖s‖ ^ 2 ≤ ‖b‖ ^ 2 / ⟪b, s⟫ := by
  have hcs := real_inner_le_norm b s
  have hs : 0 < ‖s‖ := by
    by_contra hs
    rw [le_antisymm (not_lt.1 hs) (norm_nonneg s), mul_zero] at hcs
    exact hcs.not_gt h
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) h, ← sq, ← mul_pow]
  exact pow_le_pow_left₀ h.le hcs 2

/-- If `⟪b, s⟫ > 0`, then `‖b‖² / ⟪b, s⟫ - log (⟪b, s⟫ / ‖s‖²) - 1 ≥ 0`. -/
theorem norm_sq_div_inner_sub_log_sub_one_nonneg (h : 0 < ⟪b, s⟫) :
    0 ≤ ‖b‖ ^ 2 / ⟪b, s⟫ - Real.log (⟪b, s⟫ / ‖s‖ ^ 2) - 1 := by
  obtain ⟨hq, hqw⟩ := inner_div_pos_and_le h
  linarith [Real.log_le_sub_one_of_pos hq]

/-- **A small curvature term forces the pair to be close.** If `⟪b, s⟫ > 0` and
`Φ = ‖b‖² / ⟪b, s⟫ - log (⟪b, s⟫ / ‖s‖²) - 1`, then `‖b - s‖ ≤ √Φ (3 + 2 √Φ) ‖s‖`. -/
theorem norm_sub_le_sqrt_mul_of_inner_pos (h : 0 < ⟪b, s⟫) :
    ‖b - s‖ ≤ √(‖b‖ ^ 2 / ⟪b, s⟫ - Real.log (⟪b, s⟫ / ‖s‖ ^ 2) - 1) *
      (3 + 2 * √(‖b‖ ^ 2 / ⟪b, s⟫ - Real.log (⟪b, s⟫ / ‖s‖ ^ 2) - 1)) * ‖s‖ := by
  obtain ⟨hq, hqw⟩ := inner_div_pos_and_le h
  have hΦ := norm_sq_div_inner_sub_log_sub_one_nonneg h
  have hs : ‖s‖ ≠ 0 := fun h0 ↦ by simp [h0] at hq
  -- In terms of `q` and `w`, `‖b - s‖² = (w q - 2 q + 1) ‖s‖²`.
  have hexp : ‖b - s‖ ^ 2 =
      (‖b‖ ^ 2 / ⟪b, s⟫ * (⟪b, s⟫ / ‖s‖ ^ 2) - 2 * (⟪b, s⟫ / ‖s‖ ^ 2) + 1) * ‖s‖ ^ 2 := by
    rw [norm_sub_sq_real, div_mul_div_cancel₀ h.ne']
    field_simp
  set q := ⟪b, s⟫ / ‖s‖ ^ 2
  set w := ‖b‖ ^ 2 / ⟪b, s⟫
  set d := √(w - Real.log q - 1)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd : d ^ 2 = w - Real.log q - 1 := Real.sq_sqrt hΦ
  have hr : √q ^ 2 = q := Real.sq_sqrt hq.le
  -- `log q ≤ 2 (√q - 1)` and `q ≤ w` give `(√q - 1)² ≤ Φ`.
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hq)
  rw [Real.log_sqrt hq.le] at hlog
  have hclose : |√q - 1| ≤ d := abs_le_of_sq_le_sq (by linarith) hd0
  have hr1 := (abs_le.1 hclose).2
  have hr0 := Real.sqrt_nonneg q
  -- `log q ≤ q - 1` gives `w ≤ Φ + q`, so `w q - 2 q + 1 ≤ Φ q + (q - 1)²`.
  have hw : w ≤ d ^ 2 + q := by linarith [Real.log_le_sub_one_of_pos hq]
  have hq1 : |q - 1| ≤ d * (2 + d) := by
    rw [show q - 1 = (√q - 1) * (√q + 1) by linear_combination -hr, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ √q + 1)]
    exact mul_le_mul hclose (by linarith) (by linarith) hd0
  have hq2 : √q * d ≤ d * (1 + d) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hd0
  have hkey : w * q - 2 * q + 1 ≤ (d * (3 + 2 * d)) ^ 2 := by
    calc w * q - 2 * q + 1 ≤ (√q * d) ^ 2 + |q - 1| ^ 2 := by
          rw [sq_abs, mul_pow, hr]
          linarith [mul_le_mul_of_nonneg_right hw hq.le]
      _ ≤ (√q * d + |q - 1|) ^ 2 := by
          linarith [mul_nonneg (mul_nonneg hr0 hd0) (abs_nonneg (q - 1)),
            add_sq (√q * d) |q - 1|]
      _ ≤ (d * (3 + 2 * d)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hexp, mul_pow]
  exact mul_le_mul_of_nonneg_right hkey (sq_nonneg _)

end TauCeti
