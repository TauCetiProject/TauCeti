/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Moments.AbsThird

/-!
# Global bounds for characteristic functions of laws with a third moment

Let `μ` be a centred law on `ℝ` with second moment `v` and third absolute moment `ρ`, and `φ` its
characteristic function. We prove, for every real `t` and without a restriction on the size of `t`,

* `‖φ(t)‖ ≤ exp (-v t² / 2 + 3 ρ |t|³ / 8)`;
* `‖φ(t) - exp (-v t² / 2)‖ ≤ ρ |t|³ exp (-v t² / 2 + 3 ρ |t|³ / 8)`.

The first bound is of interest where the cubic term is small compared to the quadratic one. Since it
holds for every `t`, it can be multiplied over independent summands of very different sizes, where
only the sums of the `v` and of the `ρ` are controlled. This is how the Berry–Esseen theorem uses
it.

For `v t² ≤ 2` the bounds follow from the Taylor bound `‖φ(t) - (1 - v t² / 2)‖ ≤ ρ |t|³ / 6`. For
larger `t` they follow from Lyapunov's inequality `v ^ (3 / 2) ≤ ρ`
(`MeasureTheory.MemLp.sqrt_integral_sq_pow_three_le`), by which the cubic term exceeds the
quadratic one.

## Main results

* `MeasureTheory.MemLp.norm_charFun_le_exp_cube`: the first bound.
* `MeasureTheory.MemLp.norm_charFun_sub_exp_le_cube_mul_exp`: the second bound.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Chapter V.
-/

public section

open Complex

namespace MeasureTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Lyapunov's inequality for the quantities `v t²` and `ρ |t|³` in the bounds of this file. -/
private theorem MemLp.sq_mul_pow_three_le (hμ : MemLp id 3 μ) (t : ℝ) :
    (t ^ 2 * ∫ x, x ^ 2 ∂μ) ^ 3 ≤ (|t| ^ 3 * ∫ x, |x| ^ 3 ∂μ) ^ 2 := by
  have h := hμ.sqrt_integral_sq_pow_three_le
  simp only [id_eq] at h
  have h0 : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg x
  calc (t ^ 2 * ∫ x, x ^ 2 ∂μ) ^ 3 = (|t| ^ 3 * √(∫ x, x ^ 2 ∂μ) ^ 3) ^ 2 := by
        rw [← sq_abs t]
        nth_rw 1 [← Real.sq_sqrt h0]
        ring
    _ ≤ _ := by gcongr

/-- **A Gaussian bound with a cubic correction.** The characteristic function of a centred law with
second moment `v` and third absolute moment `ρ` satisfies
`‖φ(t)‖ ≤ exp (-v t² / 2 + 3 ρ |t|³ / 8)` for every real `t`. -/
theorem MemLp.norm_charFun_le_exp_cube (hμ : MemLp id 3 μ) (h0 : ∫ x, x ∂μ = 0) (t : ℝ) :
    ‖charFun μ t‖ ≤
      Real.exp (-(t ^ 2 * ∫ x, x ^ 2 ∂μ) / 2 + 3 / 8 * (|t| ^ 3 * ∫ x, |x| ^ 3 ∂μ)) := by
  have hT := hμ.norm_charFun_sub_le_cube h0 t
  have hL := hμ.sq_mul_pow_three_le t
  have ha0 : 0 ≤ t ^ 2 * ∫ x, x ^ 2 ∂μ := by positivity
  have hc0 : 0 ≤ |t| ^ 3 * ∫ x, |x| ^ 3 ∂μ := by positivity
  rw [← ofReal_pow, ← ofReal_mul] at hT
  set a := t ^ 2 * ∫ x, x ^ 2 ∂μ
  set c := |t| ^ 3 * ∫ x, |x| ^ 3 ∂μ
  rcases le_or_gt a 2 with ha | ha
  · have h1 : ‖(1 - (a : ℂ) / 2)‖ = 1 - a / 2 := by
      rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_one, ← ofReal_sub,
        Complex.norm_of_nonneg (by linarith)]
    calc ‖charFun μ t‖ ≤ ‖(1 - (a : ℂ) / 2)‖ + ‖charFun μ t - (1 - (a : ℂ) / 2)‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ -a / 2 + 3 / 8 * c + 1 := by linarith
      _ ≤ _ := Real.add_one_le_exp _
  · refine (norm_charFun_le_one t).trans (Real.one_le_exp ?_)
    have h2 : (4 / 3 * a) ^ 2 ≤ c ^ 2 :=
      hL.trans' (by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 ha.le), sq_nonneg a])
    linarith [(pow_le_pow_iff_left₀ (by positivity) hc0 two_ne_zero).1 h2]

/-- **The Gaussian approximation of a characteristic function.** The characteristic function of a
centred law with second moment `v` and third absolute moment `ρ` satisfies
`‖φ(t) - exp (-v t² / 2)‖ ≤ ρ |t|³ exp (-v t² / 2 + 3 ρ |t|³ / 8)` for every real `t`. -/
theorem MemLp.norm_charFun_sub_exp_le_cube_mul_exp (hμ : MemLp id 3 μ) (h0 : ∫ x, x ∂μ = 0)
    (t : ℝ) :
    ‖charFun μ t - Real.exp (-(t ^ 2 * ∫ x, x ^ 2 ∂μ) / 2)‖ ≤ |t| ^ 3 * (∫ x, |x| ^ 3 ∂μ) *
      Real.exp (-(t ^ 2 * ∫ x, x ^ 2 ∂μ) / 2 + 3 / 8 * (|t| ^ 3 * ∫ x, |x| ^ 3 ∂μ)) := by
  have hT := hμ.norm_charFun_sub_le_cube h0 t
  have hL := hμ.sq_mul_pow_three_le t
  have hE := hμ.norm_charFun_le_exp_cube h0 t
  have ha0 : 0 ≤ t ^ 2 * ∫ x, x ^ 2 ∂μ := by positivity
  have hc0 : 0 ≤ |t| ^ 3 * ∫ x, |x| ^ 3 ∂μ := by positivity
  rw [← ofReal_pow, ← ofReal_mul] at hT
  set a := t ^ 2 * ∫ x, x ^ 2 ∂μ
  set c := |t| ^ 3 * ∫ x, |x| ^ 3 ∂μ
  rcases le_or_gt a 2 with ha | ha
  · have h1 : ‖(1 - (a : ℂ) / 2) - Real.exp (-a / 2)‖ ≤ a ^ 2 / 8 := by
      have hexp : Real.exp (-a / 2) ≤ 1 - a / 2 + (a / 2) ^ 2 / 2 := by
        -- `(1 + y + y² / 2) (1 - y + y² / 2) = 1 + y⁴ / 4 ≥ 1` and `1 + y + y² / 2 ≤ exp y`.
        have h2 := Real.quadratic_le_exp_of_nonneg (div_nonneg ha0 zero_le_two)
        rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        nlinarith [mul_le_mul_of_nonneg_left h2
          (by nlinarith [sq_nonneg (a / 2 - 1)] : 0 ≤ 1 - a / 2 + (a / 2) ^ 2 / 2),
          sq_nonneg ((a / 2) ^ 2)]
      have hlow := Real.one_sub_le_exp_neg (a / 2)
      rw [← neg_div] at hlow
      rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_one, ← ofReal_sub, ← ofReal_sub, norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    have h2 : a ^ 2 ≤ 3 / 2 * c := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      nlinarith [mul_nonneg (pow_nonneg ha0 3) (sub_nonneg.2 ha), sq_nonneg c]
    have h3 : Real.exp (-1) ≤ Real.exp (-a / 2 + 3 / 8 * c) := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ ‖charFun μ t - (1 - (a : ℂ) / 2)‖ + ‖(1 - (a : ℂ) / 2) - Real.exp (-a / 2)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ c * (17 / 48) := by linarith
      _ ≤ _ := by
          gcongr
          linarith [Real.exp_neg_one_gt_d9]
  · have hc : 2 ≤ c := by
      refine (pow_le_pow_iff_left₀ zero_le_two hc0 two_ne_zero).1 (hL.trans' ?_)
      linarith [pow_le_pow_left₀ zero_le_two ha.le 3]
    have h1 : Real.exp (-a / 2) ≤ Real.exp (-a / 2 + 3 / 8 * c) :=
      Real.exp_le_exp.2 (by linarith)
    calc _ ≤ ‖charFun μ t‖ + ‖(Real.exp (-a / 2) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp (-a / 2 + 3 / 8 * c) := by
          rw [Complex.norm_of_nonneg (Real.exp_nonneg _)]
          linarith
      _ ≤ _ := by gcongr

end MeasureTheory
