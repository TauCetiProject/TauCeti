/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Two consequences of the fundamental theorem of calculus for absolutely continuous functions

An absolutely continuous function `g` on `[a, x]` with `a ≤ x` changes by at most the integral of
`|g'|`: `|g x - g a| ≤ ∫ t in a..x, |deriv g t|`. This is Mathlib's
`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` followed by the triangle inequality for
integrals.

For `φ` interval integrable on `a..b`, its primitive `Φ x = ∫ t in a..x, φ t` satisfies
`∫ x in a..b, Φ x φ x = Φ b ^ 2 / 2`. The primitive is absolutely continuous with `Φ' = φ` almost
everywhere, so the identity is the integration by parts
`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub` for `Φ · Φ`. It is the step
`∫ H H' = H(a)² / 2` of Mallows' proof of Opial's inequality.

## Main results

* `AbsolutelyContinuousOnInterval.abs_sub_le_integral_abs_deriv`:
  `|g x - g a| ≤ ∫ t in a..x, |deriv g t|`.
* `intervalIntegral.integral_primitive_mul_self`:
  `∫ x in a..b, (∫ t in a..x, φ t) * φ x = (∫ t in a..b, φ t) ^ 2 / 2`.
-/

public section

open MeasureTheory Set

/-- If `g` is absolutely continuous on `[a, x]` with `a ≤ x`, then
`|g x - g a| ≤ ∫ t in a..x, |deriv g t|`. -/
theorem AbsolutelyContinuousOnInterval.abs_sub_le_integral_abs_deriv {g : ℝ → ℝ} {a x : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a x) (hax : a ≤ x) :
    |g x - g a| ≤ ∫ t in a..x, |deriv g t| := by
  rw [← hg.integral_deriv_eq_sub]
  exact intervalIntegral.abs_integral_le_integral_abs hax

/-- **The square of a primitive.** If `φ` is interval integrable on `a..b`, then
`∫ x in a..b, (∫ t in a..x, φ t) * φ x = (∫ t in a..b, φ t) ^ 2 / 2`. -/
theorem intervalIntegral.integral_primitive_mul_self {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : IntervalIntegrable φ volume a b) :
    ∫ x in a..b, (∫ t in a..x, φ t) * φ x = (∫ t in a..b, φ t) ^ 2 / 2 := by
  have hΦ := hφ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hibp := hΦ.integral_deriv_mul_eq_sub hΦ
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at hibp
  -- `Φ' = φ` almost everywhere on `a..b`.
  have hcongr : ∀ᵐ x, x ∈ uIoc a b →
      deriv (fun x ↦ ∫ t in a..x, φ t) x * (∫ t in a..x, φ t) +
          (∫ t in a..x, φ t) * deriv (fun x ↦ ∫ t in a..x, φ t) x =
        2 * ((∫ t in a..x, φ t) * φ x) := by
    filter_upwards [hφ.ae_hasDerivAt_integral] with x hx hxI
    rw [(hx (uIoc_subset_uIcc hxI) a left_mem_uIcc).deriv]
    ring
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul] at hibp
  rw [sq]
  linarith
