/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ThetaTransfer

/-!
# Büthe's `√x`-normalised transfer from `θ` to `π`

For `1 < a ≤ x` let `A(a) = π(a) - li a + (a - θ(a)) / log a`, where
`π(x) = Nat.primeCounting ⌊x⌋₊`, `θ = Chebyshev.theta` and `li` is the unoffset logarithmic
integral `TauCeti.Real.li`. The difference form
`Chebyshev.primeCounting_sub_li_sub_primeCounting_sub_li_eq` of the remainder identity, multiplied
by `log x / √x`, is
`(li x - π(x)) log x / √x = (x - θ(x)) / √x + (∫ t in a..x, (t - θ(t)) / (t log² t)) log x / √x -
A(a) log x / √x`.

A bound `c ≤ (t - θ(t)) / √t ≤ C` on `[a, x]` puts the integral between `c J(a, x)` and
`C J(a, x)`, where `J(a, x) = ∫ t in a..x, (√t log² t)⁻¹`. When `c ≤ 0 ≤ C`, a majorant
`J(a, x) ≤ (2 √x / log² x) (1 + κ / log x)` turns these terms into `(2 c / log x) (1 + κ / log x)`
and `(2 C / log x) (1 + κ / log x)`. This is the general form of the transfer in Büthe's Lemma 3
(§6): the lemma itself is the case of the majorants with `κ = 8` for `x ≥ 10⁷` and `κ = 5` for
`x ≥ 10¹⁵`, which are not proved in this file. Büthe's printed statement differs from the corrected
form here in two places: it has `+ A(a) log x / √x` in place of `- A(a) log x / √x`, and it uses the
factor `1 + 5 / log x` on the integral term already from `x = 10⁷`, where `1 + 8 / log x` is needed.

## Main results

* `Chebyshev.li_sub_primeCounting_mul_log_div_sqrt_eq`: the identity above.
* `Chebyshev.le_li_sub_primeCounting_mul_log_div_sqrt`,
  `Chebyshev.li_sub_primeCounting_mul_log_div_sqrt_le`: the transfer with the integral `J(a, x)`.
* `Chebyshev.le_li_sub_primeCounting_mul_log_div_sqrt_of_integral_le`,
  `Chebyshev.li_sub_primeCounting_mul_log_div_sqrt_le_of_integral_le`: the transfer with a
  majorant `(2 √x / log² x) (1 + κ / log x)` of `J(a, x)`.

## References

* J. Büthe, *An analytic method for bounding `ψ(x)`*, Math. Comp. 87 (2018), 1991–2009, §6,
  (6.17) and Lemma 3.
-/

public section

open MeasureTheory Set
open scoped Chebyshev Nat.Prime

namespace TauCeti.Real

/-- For `x ≥ 1`, a bound `y ≤ (√x / log² x) M` gives `y log x / √x ≤ M / log x`. -/
theorem mul_log_div_sqrt_le_div_log {x y M : ℝ} (hx : 1 ≤ x)
    (hy : y ≤ √x / Real.log x ^ 2 * M) : y * Real.log x / √x ≤ M / Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hsqrt : 0 < √x := Real.sqrt_pos.mpr (zero_lt_one.trans hx)
  rw [div_le_iff₀ hsqrt]
  calc y * Real.log x ≤ √x / Real.log x ^ 2 * M * Real.log x :=
        mul_le_mul_of_nonneg_right hy hlog.le
    _ = M / Real.log x * √x := by field_simp

end TauCeti.Real

namespace Chebyshev

open TauCeti.Real (li intervalIntegrable_div_mul_log_sq intervalIntegrable_inv_sqrt_mul_log_sq
  div_mul_log_sq_eq_div_sqrt_mul_inv mul_log_div_sqrt_le_div_log)

/-- The `√x`-normalised remainder identity: for `a, x > 1`,
`(li x - π(x)) log x / √x = (x - θ(x)) / √x + (∫ t in a..x, (t - θ(t)) / (t log² t)) log x / √x -
A(a) log x / √x`, where `A(a) = π(a) - li a + (a - θ(a)) / log a`. -/
theorem li_sub_primeCounting_mul_log_div_sqrt_eq {a x : ℝ} (ha : 1 < a) (hx : 1 < x) :
    (li x - π ⌊x⌋₊) * Real.log x / √x =
      (x - θ x) / √x + (∫ t in a..x, (t - θ t) / (t * Real.log t ^ 2)) * Real.log x / √x -
        (π ⌊a⌋₊ - li a + (a - θ a) / Real.log a) * Real.log x / √x := by
  have hid := primeCounting_sub_li_sub_primeCounting_sub_li_eq ha hx
  have hneg : ∫ t in a..x, (t - θ t) / (t * Real.log t ^ 2) =
      -∫ t in a..x, (θ t - t) / (t * Real.log t ^ 2) := by
    simp only [← intervalIntegral.integral_neg, ← neg_div, neg_sub]
  -- Write `(x - θ x) / √x` as `((x - θ x) / log x) (log x / √x)`; the rest is `hid` and `hneg`.
  rw [← div_mul_cancel₀ (x - θ x) (Real.log_pos hx).ne']
  linear_combination -(Real.log x / √x) * (hid + hneg)

/-- **Büthe's `√x`-normalised transfer, lower bound.** If `1 < a ≤ x` and
`c ≤ (t - θ(t)) / √t` for every `t ∈ [a, x]`, then
`(x - θ(x)) / √x + c J(a, x) log x / √x - A(a) log x / √x ≤ (li x - π(x)) log x / √x`, where
`J(a, x) = ∫ t in a..x, (√t log² t)⁻¹` and `A(a) = π(a) - li a + (a - θ(a)) / log a`. -/
theorem le_li_sub_primeCounting_mul_log_div_sqrt {a x c : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (hc : ∀ t ∈ Icc a x, c ≤ (t - θ t) / √t) :
    (x - θ x) / √x + c * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) * Real.log x / √x -
        (π ⌊a⌋₊ - li a + (a - θ a) / Real.log a) * Real.log x / √x ≤
      (li x - π ⌊x⌋₊) * Real.log x / √x := by
  have hx : 1 < x := ha.trans_le hax
  have hint : c * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) ≤
      ∫ t in a..x, (t - θ t) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax
      ((intervalIntegrable_inv_sqrt_mul_log_sq ha hx).const_mul c)
      (intervalIntegrable_div_mul_log_sq ha hx
        ((continuous_id.intervalIntegrable a x).sub theta_mono.intervalIntegrable)) fun t ht ↦ ?_
    rw [div_mul_log_sq_eq_div_sqrt_mul_inv _ (zero_le_one.trans (ha.le.trans ht.1))]
    exact mul_le_mul_of_nonneg_right (hc t ht) (by positivity)
  have hlog : 0 ≤ Real.log x := (Real.log_pos hx).le
  rw [li_sub_primeCounting_mul_log_div_sqrt_eq ha hx]
  gcongr

/-- **Büthe's `√x`-normalised transfer, upper bound.** If `1 < a ≤ x` and
`(t - θ(t)) / √t ≤ C` for every `t ∈ [a, x]`, then
`(li x - π(x)) log x / √x ≤ (x - θ(x)) / √x + C J(a, x) log x / √x - A(a) log x / √x`, where
`J(a, x) = ∫ t in a..x, (√t log² t)⁻¹` and `A(a) = π(a) - li a + (a - θ(a)) / log a`. -/
theorem li_sub_primeCounting_mul_log_div_sqrt_le {a x C : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (hC : ∀ t ∈ Icc a x, (t - θ t) / √t ≤ C) :
    (li x - π ⌊x⌋₊) * Real.log x / √x ≤
      (x - θ x) / √x + C * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) * Real.log x / √x -
        (π ⌊a⌋₊ - li a + (a - θ a) / Real.log a) * Real.log x / √x := by
  have hx : 1 < x := ha.trans_le hax
  have hint : ∫ t in a..x, (t - θ t) / (t * Real.log t ^ 2) ≤
      C * ∫ t in a..x, (√t * Real.log t ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax
      (intervalIntegrable_div_mul_log_sq ha hx
        ((continuous_id.intervalIntegrable a x).sub theta_mono.intervalIntegrable))
      ((intervalIntegrable_inv_sqrt_mul_log_sq ha hx).const_mul C) fun t ht ↦ ?_
    rw [div_mul_log_sq_eq_div_sqrt_mul_inv _ (zero_le_one.trans (ha.le.trans ht.1))]
    exact mul_le_mul_of_nonneg_right (hC t ht) (by positivity)
  have hlog : 0 ≤ Real.log x := (Real.log_pos hx).le
  rw [li_sub_primeCounting_mul_log_div_sqrt_eq ha hx]
  gcongr

/-- **Büthe's `√x`-normalised transfer, lower bound with a majorant of the integral.** If
`1 < a ≤ x`, `c ≤ 0`, `c ≤ (t - θ(t)) / √t` for every `t ∈ [a, x]`, and
`J(a, x) = ∫ t in a..x, (√t log² t)⁻¹ ≤ (2 √x / log² x) (1 + κ / log x)`, then
`(x - θ(x)) / √x + (2 c / log x) (1 + κ / log x) - A(a) log x / √x ≤ (li x - π(x)) log x / √x`,
where `A(a) = π(a) - li a + (a - θ(a)) / log a`. -/
theorem le_li_sub_primeCounting_mul_log_div_sqrt_of_integral_le {a x c κ : ℝ} (ha : 1 < a)
    (hax : a ≤ x) (hc0 : c ≤ 0) (hc : ∀ t ∈ Icc a x, c ≤ (t - θ t) / √t)
    (hJ : ∫ t in a..x, (√t * Real.log t ^ 2)⁻¹ ≤
      2 * √x / Real.log x ^ 2 * (1 + κ / Real.log x)) :
    (x - θ x) / √x + 2 * c / Real.log x * (1 + κ / Real.log x) -
        (π ⌊a⌋₊ - li a + (a - θ a) / Real.log a) * Real.log x / √x ≤
      (li x - π ⌊x⌋₊) * Real.log x / √x := by
  refine le_trans ?_ (le_li_sub_primeCounting_mul_log_div_sqrt ha hax hc)
  linear_combination
    mul_le_mul_of_nonpos_left (mul_log_div_sqrt_le_div_log (M := 2 * (1 + κ / Real.log x))
      (ha.trans_le hax).le (hJ.trans_eq (by ring))) hc0

/-- **Büthe's `√x`-normalised transfer, upper bound with a majorant of the integral.** If
`1 < a ≤ x`, `0 ≤ C`, `(t - θ(t)) / √t ≤ C` for every `t ∈ [a, x]`, and
`J(a, x) = ∫ t in a..x, (√t log² t)⁻¹ ≤ (2 √x / log² x) (1 + κ / log x)`, then
`(li x - π(x)) log x / √x ≤ (x - θ(x)) / √x + (2 C / log x) (1 + κ / log x) - A(a) log x / √x`,
where `A(a) = π(a) - li a + (a - θ(a)) / log a`. -/
theorem li_sub_primeCounting_mul_log_div_sqrt_le_of_integral_le {a x C κ : ℝ} (ha : 1 < a)
    (hax : a ≤ x) (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc a x, (t - θ t) / √t ≤ C)
    (hJ : ∫ t in a..x, (√t * Real.log t ^ 2)⁻¹ ≤
      2 * √x / Real.log x ^ 2 * (1 + κ / Real.log x)) :
    (li x - π ⌊x⌋₊) * Real.log x / √x ≤
      (x - θ x) / √x + 2 * C / Real.log x * (1 + κ / Real.log x) -
        (π ⌊a⌋₊ - li a + (a - θ a) / Real.log a) * Real.log x / √x := by
  refine (li_sub_primeCounting_mul_log_div_sqrt_le ha hax hC).trans ?_
  linear_combination
    mul_le_mul_of_nonneg_left (mul_log_div_sqrt_le_div_log (M := 2 * (1 + κ / Real.log x))
      (ha.trans_le hax).le (hJ.trans_eq (by ring))) hC0

end Chebyshev
