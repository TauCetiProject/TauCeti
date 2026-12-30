/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The curvature term of a secant pair controls the distance of the pair

For vectors `b` and `s` of a real inner product space with `⟪b, s⟫ > 0` let

`Φ = ‖b‖² / ⟪b, s⟫ - log (⟪b, s⟫ / ‖s‖²) - 1`.

Then `Φ ≥ 0`, and `‖b - s‖ ≤ √Φ (3 + 2 √Φ) ‖s‖`, so `b` is close to `s`, relative to the size of
`s`, when `Φ` is small. The opposite estimate, that `Φ` is small when `b` is close to `s`, is
`TauCeti.norm_sq_div_inner_sub_log_sub_one_le`. The BFGS update of a positive definite matrix `B`
along a step `s` with gradient change `y` changes `trace B - log (det B)` by the difference of the
values of `Φ` at `b = y` and at `b = B s`.

## Main results

* `TauCeti.norm_sq_div_inner_sub_log_sub_one_nonneg`: `Φ ≥ 0`.
* `TauCeti.norm_sub_le_sqrt_mul_of_inner_pos`: `‖b - s‖ ≤ √Φ (3 + 2 √Φ) ‖s‖`.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, proof of
  Theorem 6.6, pp. 158–160.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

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
