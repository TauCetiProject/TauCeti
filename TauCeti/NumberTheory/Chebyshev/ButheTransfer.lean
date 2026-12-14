/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
public import TauCeti.NumberTheory.Chebyshev.ThetaTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Exp.ExpIntegralSeries
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Bounds

/-!
# The unoffset remainder identity and Büthe's transfers from `θ` to `π`

This file pairs the prime-counting function `π(x) = Nat.primeCounting ⌊x⌋₊` with the unoffset
logarithmic integral `li x` (`TauCeti.Real.li`), the normalisation of Schoenfeld, Büthe, and
Trudgian. Since `li x = Li x + li 2` for `x > 1`, the exact remainder identity of
`TauCeti.NumberTheory.Chebyshev.ThetaTransfer` transfers directly to `li`, giving Büthe's identity

`li x - π(x) = (x - θ(x)) / log x + ∫ t in a..x, (t - θ(t)) / (t log² t) - A(a)`

for `a, x > 1`, where `A(a) = π(a) - li a + (a - θ(a)) / log a`.

From this identity we establish two transfers from Büthe (2018, §6, Lemma 3):

* **The `√x`-normalised transfer**: bounding `(t - θ(t)) / √t` between `c ≤ 0` and `C ≥ 0` on
  `[a, x]` yields two-sided bounds for `(li x - π(x)) log x / √x` through the explicit integral
  estimate `∫ t in a..x, (√t log² t)⁻¹ ≤ (2 √x / log² x) (1 + κ / log x)`, proved for `a ≥ 12`
  with `κ = 8` for `x ≥ 10⁷` and `κ = 5` for `x ≥ 10¹⁵`. Note that the printed form of Büthe's
  Lemma 3 carries the opposite sign on `A(a) log x / √x` and the factor `1 + 5 / log x` from `10⁷`;
  here we prove the exact sign `-A(a) log x / √x` and the valid thresholds `1 + 8 / log x` from
  `10⁷` and `1 + 5 / log x` from `10¹⁵`.
* **The positivity transfer**: `π(x) < li x` holds for every `x ≥ 3 / 2` such that `θ(t) ≤ t` on
  `(10, x]` (in particular unconditionally for `3 / 2 ≤ x ≤ 10`), because `A(10) < 0`.

## Main results

* `Chebyshev.primeCounting_sub_li_eq`,
  `Chebyshev.primeCounting_sub_li_sub_primeCounting_sub_li_eq`, `Chebyshev.li_sub_primeCounting_eq`,
  `Chebyshev.abs_primeCounting_sub_li_le`: the unoffset remainder identity, its difference forms,
  and the two-sided `θ`-to-`π` transfer for `li`.
* `Chebyshev.integral_inv_sqrt_mul_log_sq_le_of_le`,
  `Chebyshev.integral_inv_sqrt_mul_log_sq_le_eight`,
  `Chebyshev.integral_inv_sqrt_mul_log_sq_le_five`: explicit upper bounds for
  `∫ t in a..x, (√t log² t)⁻¹`.
* `Chebyshev.le_li_sub_primeCounting_mul_log_div_sqrt`,
  `Chebyshev.li_sub_primeCounting_mul_log_div_sqrt_le`,
  `Chebyshev.le_li_sub_primeCounting_mul_log_div_sqrt_of_le_eight`,
  `Chebyshev.li_sub_primeCounting_mul_log_div_sqrt_le_of_le_eight`,
  `Chebyshev.le_li_sub_primeCounting_mul_log_div_sqrt_of_le_five`,
  `Chebyshev.li_sub_primeCounting_mul_log_div_sqrt_le_of_le_five`: Büthe's `√x`-normalised transfer.
* `Chebyshev.primeCounting_lt_li_of_theta_le`: Büthe's positivity transfer `π(x) < li x`.

## References

* J. Büthe, *An analytic method for bounding `ψ(x)`*, Math. Comp. 87 (2018), 1991–2009, §6,
  Lemma 3.
* L. Schoenfeld, *Sharper bounds for the Chebyshev functions `θ(x)` and `ψ(x)`. II*, Math. Comp. 30
  (1976), 337–360.
* T. Trudgian, *Updating the error term in the prime number theorem*, Ramanujan J. 39 (2016),
  225–234.
-/

public section

open MeasureTheory Set
open scoped Chebyshev Nat.Prime

namespace Chebyshev

open TauCeti.Real (li logIntegral li_eq_logIntegral_add_li_two strictMonoOn_li
  integral_inv_log_eq_li_sub_li intervalIntegrable_div_mul_log_sq)

/-! ### The unoffset remainder identity for `li` -/

/-- **The exact remainder between `π` and `li`.** For `x > 1`,
`π(x) - li x = (θ(x) - x) / log x + ∫ t in 2..x, (θ(t) - t) / (t log² t) + 2 / log 2 - li 2`. -/
theorem primeCounting_sub_li_eq {x : ℝ} (hx : 1 < x) :
    (π ⌊x⌋₊ : ℝ) - li x =
      (θ x - x) / Real.log x + (∫ t in (2 : ℝ)..x, (θ t - t) / (t * Real.log t ^ 2)) +
        2 / Real.log 2 - li 2 := by
  rw [li_eq_logIntegral_add_li_two hx]
  linarith [primeCounting_sub_logIntegral_eq hx]

/-- **The difference form of the `li` remainder identity.** For `x₀, x > 1`,
`(π(x) - li x) - (π(x₀) - li x₀)` equals
`(θ(x) - x) / log x - (θ(x₀) - x₀) / log x₀ + ∫ t in x₀..x, (θ(t) - t) / (t log² t)`. -/
theorem primeCounting_sub_li_sub_primeCounting_sub_li_eq {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : 1 < x) :
    ((π ⌊x⌋₊ : ℝ) - li x) - ((π ⌊x₀⌋₊ : ℝ) - li x₀) =
      (θ x - x) / Real.log x - (θ x₀ - x₀) / Real.log x₀ +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) := by
  rw [li_eq_logIntegral_add_li_two hx, li_eq_logIntegral_add_li_two hx₀]
  linarith [primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq hx₀ hx]

/-- **Büthe's remainder identity.** For `a, x > 1`,
`li x - π(x) = (x - θ(x)) / log x + ∫ t in a..x, (t - θ(t)) / (t log² t) - A(a)`,
where `A(a) = π(a) - li a + (a - θ(a)) / log a`. -/
theorem li_sub_primeCounting_eq {a x : ℝ} (ha : 1 < a) (hx : 1 < x) :
    li x - (π ⌊x⌋₊ : ℝ) =
      (x - θ x) / Real.log x + (∫ t in a..x, (t - θ t) / (t * Real.log t ^ 2)) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) := by
  have hdiff := primeCounting_sub_li_sub_primeCounting_sub_li_eq ha hx
  have hneg : (∫ t in a..x, (t - θ t) / (t * Real.log t ^ 2)) =
      -(∫ t in a..x, (θ t - t) / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hneg]
  have hx' : (x - θ x) / Real.log x = -((θ x - x) / Real.log x) := by ring
  have ha' : (a - θ a) / Real.log a = -((θ a - a) / Real.log a) := by ring
  linarith

/-- **The transfer of a `θ`-bound to `π - li`.** If `|θ(t) - t| ≤ t ε(t)` on `[x₀, x]` with
`1 < x₀ ≤ x`, then `|π(x) - li x|` is at most
`|π(x₀) - li x₀| + x ε(x) / log x + x₀ ε(x₀) / log x₀ + ∫ t in x₀..x, ε(t) / log² t`. -/
theorem abs_primeCounting_sub_li_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx₀x : x₀ ≤ x)
    (hε : IntervalIntegrable ε volume x₀ x) (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - li x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀| + x * ε x / Real.log x + x₀ * ε x₀ / Real.log x₀ +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hx : 1 < x := hx₀.trans_le hx₀x
  have hdiff := primeCounting_sub_li_sub_primeCounting_sub_li_eq hx₀ hx
  have hint := TauCeti.Real.abs_integral_div_mul_log_sq_le_integral_div_log_sq hx₀ hx₀x hε h
  have hbx : |(θ x - x) / Real.log x| ≤ x * ε x / Real.log x := by
    rw [abs_div, abs_of_pos (Real.log_pos hx)]
    exact div_le_div_of_nonneg_right (h x ⟨hx₀x, le_rfl⟩) (Real.log_pos hx).le
  have hbx₀ : |(θ x₀ - x₀) / Real.log x₀| ≤ x₀ * ε x₀ / Real.log x₀ := by
    rw [abs_div, abs_of_pos (Real.log_pos hx₀)]
    exact div_le_div_of_nonneg_right (h x₀ ⟨le_rfl, hx₀x⟩) (Real.log_pos hx₀).le
  have hrew : (π ⌊x⌋₊ : ℝ) - li x = ((π ⌊x₀⌋₊ : ℝ) - li x₀) + (θ x - x) / Real.log x -
      (θ x₀ - x₀) / Real.log x₀ + ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) := by linarith
  rw [hrew]
  calc
    |((π ⌊x₀⌋₊ : ℝ) - li x₀) + (θ x - x) / Real.log x - (θ x₀ - x₀) / Real.log x₀ +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2)|
      ≤ |((π ⌊x₀⌋₊ : ℝ) - li x₀) + (θ x - x) / Real.log x - (θ x₀ - x₀) / Real.log x₀| +
          |∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2)| := abs_add_le _ _
    _ ≤ |((π ⌊x₀⌋₊ : ℝ) - li x₀) + (θ x - x) / Real.log x| + |(θ x₀ - x₀) / Real.log x₀| +
          |∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2)| := by gcongr; exact abs_sub _ _
    _ ≤ |(π ⌊x₀⌋₊ : ℝ) - li x₀| + |(θ x - x) / Real.log x| + |(θ x₀ - x₀) / Real.log x₀| +
          |∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2)| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-! ### Explicit bounds on `∫ t in a..x, (√t * log t ^ 2)⁻¹` -/

private theorem continuousOn_inv_sqrt_mul_log_sq :
    ContinuousOn (fun t : ℝ ↦ (√t * Real.log t ^ 2)⁻¹) (Ioi 1) := by
  refine ContinuousOn.inv₀ ?_ fun _ ht ↦
    mul_ne_zero (Real.sqrt_pos.mpr (zero_lt_one.trans ht)).ne' (pow_ne_zero 2 (Real.log_pos ht).ne')
  exact Real.continuous_sqrt.continuousOn.mul
    ((Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt (zero_lt_one.trans ht)).pow 2)

private theorem intervalIntegrable_inv_sqrt_mul_log_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ (√t * Real.log t ^ 2)⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable <|
    continuousOn_inv_sqrt_mul_log_sq.mono fun _ (ht : _ ∈ uIcc a b) ↦ (lt_min ha hb).trans_le ht.1

private theorem intervalIntegrable_exp_half_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ ↦ Real.exp (u / 2) / u ^ 2) volume a b :=
  ContinuousOn.intervalIntegrable <|
    (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
      (continuous_pow 2).continuousOn fun _ hu ↦ pow_ne_zero 2 ((lt_min ha hb).trans_le hu.1).ne'

private theorem integral_inv_sqrt_mul_log_sq_eq_exp_div_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫ t in a..b, (√t * Real.log t ^ 2)⁻¹) =
      ∫ u in Real.log a..Real.log b, Real.exp (u / 2) / u ^ 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := Real.log a) (b := Real.log b)
    (f := Real.exp) (f' := Real.exp) (g := fun t : ℝ ↦ (√t * Real.log t ^ 2)⁻¹)
    (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
    (continuousOn_inv_sqrt_mul_log_sq.mono fun t ht ↦ by
      rcases ht with ⟨u, hu, rfl⟩
      exact Real.one_lt_exp_iff.mpr ((lt_min (Real.log_pos ha) (Real.log_pos hb)).trans_le hu.1))
  rw [Real.exp_log (zero_lt_one.trans ha), Real.exp_log (zero_lt_one.trans hb)] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hu0 : 0 < u := (lt_min (Real.log_pos ha) (Real.log_pos hb)).trans_le hu.1
  simp only [Function.comp_def, Real.log_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]
  have hsq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by rw [← Real.exp_add]; ring_nf
  have hdiv : u * (1 / 2) = u / 2 := by ring
  rw [hsq, hdiv]
  field_simp [Real.exp_ne_zero, hu0.ne']

private theorem hasDerivAt_butheMajorant (κ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ (2 * √t / Real.log t ^ 2) * (1 + κ / Real.log t))
      ((1 + (κ - 4) / Real.log x - 6 * κ / Real.log x ^ 2) / (√x * Real.log x ^ 2)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hs : √x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √x)) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (1 / 2 : ℝ)) (Or.inl hx0.ne')
    have hcongr : Real.sqrt = fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
    rw [hcongr]
    refine h.congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx0.le]
    dsimp only; ring
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have h1 := (hsqrt.const_mul 2).div (hlog.pow 2) (pow_ne_zero 2 hl)
  have h2 := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_const x κ).div hlog hl)
  refine (h1.mul h2).congr_deriv ?_
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0.le
  simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  field_simp [hx0.ne', hl, hs]
  rw [hsq]; ring

private theorem intervalIntegrable_butheMajorant_deriv (κ : ℝ) {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦
      (1 + (κ - 4) / Real.log t - 6 * κ / Real.log t ^ 2) / (√t * Real.log t ^ 2)) volume x₀ x := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hx₀x]
  have hlogc : ContinuousOn Real.log (Icc x₀ x) :=
    Real.continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans (hx₀.trans_le ht.1)).ne'
  have hlognz : ∀ t ∈ Icc x₀ x, Real.log t ≠ 0 := fun _ ht ↦ (Real.log_pos (hx₀.trans_le ht.1)).ne'
  exact ((continuousOn_const.add (continuousOn_const.div hlogc hlognz)).sub
    (continuousOn_const.div (hlogc.pow 2) fun t ht ↦ pow_ne_zero 2 (hlognz t ht))).div
    (Real.continuous_sqrt.continuousOn.mul (hlogc.pow 2)) fun t ht ↦
      mul_ne_zero (Real.sqrt_pos.mpr (zero_lt_one.trans (hx₀.trans_le ht.1))).ne'
        (pow_ne_zero 2 (hlognz t ht))

/-- **Tail monotonicity for Büthe's integral majorant.** For `κ > 4`, once `x₀ ≥ exp (6κ / (κ - 4))`
and `∫ t in a..x₀, (√t log² t)⁻¹ ≤ (2 √x₀ / log² x₀) (1 + κ / log x₀)`, the same upper bound holds
for every `x ≥ x₀`. -/
theorem integral_inv_sqrt_mul_log_sq_le_of_le {κ a x₀ x : ℝ} (hκ : 4 < κ) (ha : 1 < a)
    (hx₀x : x₀ ≤ x) (hexp : Real.exp (6 * κ / (κ - 4)) ≤ x₀)
    (h0 : (∫ t in a..x₀, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √x₀ / Real.log x₀ ^ 2) * (1 + κ / Real.log x₀)) :
    (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √x / Real.log x ^ 2) * (1 + κ / Real.log x) := by
  have hx₀ : 1 < x₀ := (Real.one_lt_exp_iff.mpr (by positivity)).trans_le hexp
  have hx : 1 < x := hx₀.trans_le hx₀x
  have hintG := intervalIntegrable_butheMajorant_deriv κ hx₀ hx₀x
  have hftc : (∫ t in x₀..x,
      (1 + (κ - 4) / Real.log t - 6 * κ / Real.log t ^ 2) / (√t * Real.log t ^ 2)) =
      (2 * √x / Real.log x ^ 2) * (1 + κ / Real.log x) -
        (2 * √x₀ / Real.log x₀ ^ 2) * (1 + κ / Real.log x₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (2 * √t / Real.log t ^ 2) * (1 + κ / Real.log t))
      (fun _ ht ↦ hasDerivAt_butheMajorant κ (hx₀.trans_le (uIcc_of_le hx₀x ▸ ht).1)) hintG
  have hG : (∫ t in x₀..x, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √x / Real.log x ^ 2) * (1 + κ / Real.log x) -
        (2 * √x₀ / Real.log x₀ ^ 2) * (1 + κ / Real.log x₀) := by
    rw [← hftc]
    refine intervalIntegral.integral_mono_on hx₀x (intervalIntegrable_inv_sqrt_mul_log_sq hx₀ hx)
      hintG fun t ht ↦ ?_
    have hlt : 0 < Real.log t := Real.log_pos (hx₀.trans_le ht.1)
    have hlog_ge : 6 * κ / (κ - 4) ≤ Real.log t := by
      rw [← Real.log_exp (6 * κ / (κ - 4))]
      exact Real.log_le_log (Real.exp_pos _) (hexp.trans ht.1)
    have h1 : 6 * κ ≤ Real.log t * (κ - 4) := (div_le_iff₀ (by linarith)).mp hlog_ge
    have h2 : 6 * κ / Real.log t ^ 2 ≤ (κ - 4) / Real.log t := by
      rw [div_le_div_iff₀ (pow_pos hlt 2) hlt]; nlinarith
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_sqrt_mul_log_sq ha hx₀) (intervalIntegrable_inv_sqrt_mul_log_sq hx₀ hx)
  linarith

private theorem le_exp_nat (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

private theorem exp_nat_le (k : ℕ) : Real.exp k ≤ (2.7182818286 : ℝ) ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le k

private theorem two_point_four_eight_le_log_twelve : (2.48 : ℝ) ≤ Real.log 12 := by
  have h12 : (12 : ℝ) = 16 * (1 - 1 / 4) := by norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hlo := (abs_le.mp (TauCeti.abs_log_mul_one_sub_sub_le (c := (16 : ℝ))
    (u := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 4)).1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hlo
  rw [← h12, hlog16] at hlo
  norm_num at hlo
  linarith [Real.log_two_gt_d9]

private theorem log_ten_eq : Real.log 10 = 3 * Real.log 2 - Real.log (1 - (5 : ℝ)⁻¹) := by
  rw [show (3 : ℝ) * Real.log 2 = Real.log 8 by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num]
  rw [← Real.log_div (by norm_num) (by norm_num)]
  norm_num

private theorem le_log_ten : (2.3025847 : ℝ) ≤ Real.log 10 := by
  have h10 := log_ten_eq
  have hser := Real.neg_log_one_sub_inv_sub_sum_Icc_nonneg (x := (5 : ℝ)) (by norm_num) 7
  norm_num [Finset.sum_Icc_succ_top] at h10 hser
  linarith [Real.log_two_gt_d9]

private theorem log_ten_le : Real.log 10 ≤ 2.3025852 := by
  have h10 := log_ten_eq
  have hser := Real.neg_log_one_sub_inv_sub_sum_Icc_le (x := (5 : ℝ)) (by norm_num) 10
  norm_num [Finset.sum_Icc_succ_top] at h10 hser
  linarith [Real.log_two_lt_d9]

private theorem hasDerivAt_exp_half (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2)) (Real.exp (u / 2) / 2) u := by
  have h := (Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
  simpa only [Function.comp_def, id_eq, mul_one_div] using h

private theorem hasDerivAt_exp_half_div_sq {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2) / t ^ 2)
      (Real.exp (u / 2) * (u - 4) / (2 * u ^ 3)) u := by
  refine ((hasDerivAt_exp_half u).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu)).congr_deriv ?_
  field_simp [hu]; ring

private theorem hasDerivAt_exp_half_div_sq_deriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2) * (t - 4) / (2 * t ^ 3))
      (Real.exp (u / 2) * ((u - 4) ^ 2 + 8) / (4 * u ^ 4)) u := by
  have hnum := (hasDerivAt_exp_half u).mul ((hasDerivAt_id u).sub_const 4)
  have hden := (hasDerivAt_pow 3 u).const_mul 2
  refine (hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 3 hu))).congr_deriv ?_
  simp only [Pi.mul_apply, id_eq]
  field_simp [hu]; ring

private theorem convexOn_exp_half_div_sq :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ Real.exp (u / 2) / u ^ 2) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
      (continuous_pow 2).continuousOn fun _ hu ↦ pow_ne_zero 2 (ne_of_gt hu)
  · rw [interior_Ioi]
    exact fun _ hu ↦
      (hasDerivAt_exp_half_div_sq (ne_of_gt hu)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    refine DifferentiableOn.congr (fun _ hu ↦
        (hasDerivAt_exp_half_div_sq_deriv (ne_of_gt hu)).differentiableAt.differentiableWithinAt)
      (fun _ hu ↦ (hasDerivAt_exp_half_div_sq (ne_of_gt hu)).deriv)
  · rw [interior_Ioi]
    intro u hu
    have heq : deriv (fun t : ℝ ↦ Real.exp (t / 2) / t ^ 2) =ᶠ[nhds u]
        fun t : ℝ ↦ Real.exp (t / 2) * (t - 4) / (2 * t ^ 3) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      exact (hasDerivAt_exp_half_div_sq (ne_of_gt ht)).deriv
    have hd2 := (hasDerivAt_exp_half_div_sq_deriv (ne_of_gt hu)).congr_of_eventuallyEq heq
    change 0 ≤ deriv (deriv fun t : ℝ ↦ Real.exp (t / 2) / t ^ 2) u
    rw [hd2.deriv]
    positivity

private theorem integral_exp_half_div_sq_le_trapezoid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, Real.exp (u / 2) / u ^ 2) ≤
      (b - a) * (Real.exp (a / 2) / a ^ 2 + Real.exp (b / 2) / b ^ 2) / 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  let f : ℝ → ℝ := fun u ↦ Real.exp (u / 2) / u ^ 2
  let L : ℝ → ℝ := fun u ↦ ((b - u) / (b - a)) * f a + ((u - a) / (b - a)) * f b
  have hcontL : Continuous L :=
    (((continuous_const.sub continuous_id).div_const (b - a)).mul continuous_const).add
      (((continuous_id.sub continuous_const).div_const (b - a)).mul continuous_const)
  have hmono : (∫ u in a..b, f u) ≤ ∫ u in a..b, L u := by
    refine intervalIntegral.integral_mono_on hab
      (intervalIntegrable_exp_half_div_sq ha (ha.trans hlt))
      (hcontL.intervalIntegrable a b) fun u hu ↦ ?_
    have h1 : 0 ≤ (b - u) / (b - a) := div_nonneg (sub_nonneg.mpr hu.2) hba.le
    have h2 : 0 ≤ (u - a) / (b - a) := div_nonneg (sub_nonneg.mpr hu.1) hba.le
    have hsum : (b - u) / (b - a) + (u - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
    have hpt : ((b - u) / (b - a)) * a + ((u - a) / (b - a)) * b = u := by
      field_simp [hba.ne']; ring
    simpa [L, smul_eq_mul, hpt] using convexOn_exp_half_div_sq.2 ha (ha.trans hlt) h1 h2 hsum
  have hintL : (∫ u in a..b, L u) = (b - a) * (f a + f b) / 2 := by
    let G : ℝ → ℝ := fun t ↦
      (-(b - t) ^ 2 / (2 * (b - a))) * f a + ((t - a) ^ 2 / (2 * (b - a))) * f b
    have hF : ∀ u ∈ uIcc a b, HasDerivAt G (L u) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(b - t) ^ 2 / (2 * (b - a))) ((b - u) / (b - a)) u := by
        refine ((((hasDerivAt_const u b).sub (hasDerivAt_id u)).pow 2).neg.div_const
          (2 * (b - a))).congr_deriv ?_
        simp only [Pi.sub_apply, id_eq]; field_simp [hba.ne']; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / (2 * (b - a))) ((u - a) / (b - a)) u := by
        refine ((((hasDerivAt_id u).sub_const a).pow 2).div_const (2 * (b - a))).congr_deriv ?_
        simp only [id_eq]; field_simp [hba.ne']; ring
      exact (hd1.mul_const (f a)).add (hd2.mul_const (f b))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcontL.intervalIntegrable a b)]
    dsimp only [G]; field_simp [hba.ne']; ring
  exact hmono.trans_eq hintL

private theorem integral_exp_half_div_sq_log_twelve_four_le :
    (∫ u in Real.log 12..4, Real.exp (u / 2) / u ^ 2) ≤ 0.87 := by
  have h12 : (2.48 : ℝ) ≤ Real.log 12 := two_point_four_eight_le_log_twelve
  have h4 : Real.log 12 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := le_exp_nat 4; norm_num at this ⊢; linarith
  have hanti : AntitoneOn (fun u : ℝ ↦ Real.exp (u / 2) / u ^ 2) (Icc (Real.log 12) 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
        (continuous_pow 2).continuousOn fun _ hu ↦ pow_ne_zero 2 (by linarith [hu.1])
    · exact fun _ hu ↦
        (hasDerivAt_exp_half_div_sq
          (by linarith [(interior_subset hu).1])).differentiableAt.differentiableWithinAt
    · intro u hu
      have hmem := interior_subset hu
      have hu0 : 0 < u := by linarith [hmem.1]
      rw [(hasDerivAt_exp_half_div_sq hu0.ne').deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hmem.2])) (by positivity)
  have hexp125 : Real.exp (5 / 4 : ℝ) ≤ 3.5 := by
    have hpow : Real.exp (5 / 4 : ℝ) ^ 4 ≤ (3.5 : ℝ) ^ 4 := by
      rw [← Real.exp_natCast_mul]
      have h5 := exp_nat_le 5
      norm_num at h5 ⊢
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have hlog12_le : Real.log 12 ≤ 5 / 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hpow : (12 : ℝ) ^ 2 ≤ Real.exp (5 / 2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      have h5 := le_exp_nat 5
      norm_num at h5 ⊢
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_nonneg _) hpow
  have hf_le : ∀ u ∈ Icc (Real.log 12) 4, Real.exp (u / 2) / u ^ 2 ≤ 3.5 / 2.48 ^ 2 := fun u hu ↦
    (hanti ⟨le_rfl, h4⟩ hu hu.1).trans
      (div_le_div₀ (by norm_num) ((Real.exp_le_exp.mpr (by linarith)).trans hexp125)
        (by positivity) (pow_le_pow_left₀ (by norm_num) h12 2))
  have hint := intervalIntegral.integral_mono_on h4
    (intervalIntegrable_exp_half_div_sq (by linarith) (by norm_num))
    intervalIntegrable_const hf_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  nlinarith

private theorem integral_exp_half_div_sq_log_twelve_twelve_le :
    (∫ u in Real.log 12..12, Real.exp (u / 2) / u ^ 2) ≤ 9.93 := by
  have hlog12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hsplit : (∫ u in Real.log 12..12, Real.exp (u / 2) / u ^ 2) =
      (∫ u in Real.log 12..4, Real.exp (u / 2) / u ^ 2) +
      (∫ u in (4 : ℝ)..6, Real.exp (u / 2) / u ^ 2) +
      (∫ u in (6 : ℝ)..8, Real.exp (u / 2) / u ^ 2) +
      (∫ u in (8 : ℝ)..10, Real.exp (u / 2) / u ^ 2) +
      (∫ u in (10 : ℝ)..12, Real.exp (u / 2) / u ^ 2) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_half_div_sq hlog12 (by norm_num))
      (intervalIntegrable_exp_half_div_sq (a := 4) (b := 6) (by norm_num) (by norm_num))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_half_div_sq hlog12 (by norm_num))
      (intervalIntegrable_exp_half_div_sq (a := 6) (b := 8) (by norm_num) (by norm_num))
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_half_div_sq hlog12 (by norm_num))
      (intervalIntegrable_exp_half_div_sq (a := 8) (b := 10) (by norm_num) (by norm_num))
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_half_div_sq hlog12 (by norm_num))
      (intervalIntegrable_exp_half_div_sq (a := 10) (b := 12) (by norm_num) (by norm_num))
    linarith
  have ht1 := integral_exp_half_div_sq_le_trapezoid (a := 4) (b := 6) (by norm_num) (by norm_num)
  have ht2 := integral_exp_half_div_sq_le_trapezoid (a := 6) (b := 8) (by norm_num) (by norm_num)
  have ht3 := integral_exp_half_div_sq_le_trapezoid (a := 8) (b := 10) (by norm_num) (by norm_num)
  have ht4 := integral_exp_half_div_sq_le_trapezoid (a := 10) (b := 12) (by norm_num) (by norm_num)
  have he2 := exp_nat_le 2
  have he3 := exp_nat_le 3
  have he4 := exp_nat_le 4
  have he5 := exp_nat_le 5
  have he6 := exp_nat_le 6
  norm_num at he2 he3 he4 he5 he6 ht1 ht2 ht3 ht4
  linarith [integral_exp_half_div_sq_log_twelve_four_le]

private theorem integral_exp_half_div_sq_le_sub_of_hasDerivAt {F F' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hF : ∀ u ∈ Icc a b, HasDerivAt F (F' u) u)
    (hF' : ContinuousOn F' (Icc a b))
    (hle : ∀ u ∈ Icc a b, Real.exp (u / 2) / u ^ 2 ≤ F' u) :
    (∫ u in a..b, Real.exp (u / 2) / u ^ 2) ≤ F b - F a := by
  have hftc : (∫ u in a..b, F' u) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hF u (uIcc_of_le hab ▸ hu))
      ((uIcc_of_le hab ▸ hF').intervalIntegrable)
  rw [← hftc]
  exact intervalIntegral.integral_mono_on hab
    (intervalIntegrable_exp_half_div_sq ha (ha.trans_le hab))
    ((uIcc_of_le hab ▸ hF').intervalIntegrable) hle

private theorem integral_exp_half_div_sq_le_sub_f2 {a b : ℝ} (ha : 12 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, Real.exp (u / 2) / u ^ 2) ≤
      (2 * Real.exp (b / 2) / b ^ 2) * (1 + 4 / b + 72 / b ^ 2) -
        (2 * Real.exp (a / 2) / a ^ 2) * (1 + 4 / a + 72 / a ^ 2) := by
  let F : ℝ → ℝ := fun u ↦ (2 * Real.exp (u / 2) / u ^ 2) * (1 + 4 / u + 72 / u ^ 2)
  let F' : ℝ → ℝ := fun u ↦ Real.exp (u / 2) / u ^ 2 * (1 + 48 / u ^ 2 - 576 / u ^ 3)
  refine integral_exp_half_div_sq_le_sub_of_hasDerivAt (F := F) (F' := F') (by linarith) hab
    (fun u hu ↦ ?_) ?_ (fun u hu ↦ ?_)
  · have hu0 : u ≠ 0 := by linarith [hu.1]
    have h1 := ((hasDerivAt_exp_half u).const_mul 2).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
    have h2 := ((hasDerivAt_const u (1 : ℝ)).add
      ((hasDerivAt_const u 4).div (hasDerivAt_id u) hu0)).add
      ((hasDerivAt_const u 72).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0))
    refine (h1.mul h2).congr_deriv ?_
    simp only [F', Pi.add_apply, Pi.div_apply, id_eq]; field_simp [hu0]; ring
  · have hnz : ∀ u ∈ Icc a b, u ≠ 0 := fun _ hu ↦ by linarith [hu.1]
    exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
      (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2 (hnz u hu)).mul
      ((continuousOn_const.add (continuousOn_const.div (continuous_pow 2).continuousOn
        fun u hu ↦ pow_ne_zero 2 (hnz u hu))).sub
        (continuousOn_const.div (continuous_pow 3).continuousOn
          fun u hu ↦ pow_ne_zero 3 (hnz u hu)))
  · have hu12 : 12 ≤ u := ha.trans hu.1
    have hfac : 1 ≤ 1 + 48 / u ^ 2 - 576 / u ^ 3 := by
      have : 576 / u ^ 3 ≤ 48 / u ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    simpa [F'] using mul_le_mul_of_nonneg_left hfac (div_nonneg (Real.exp_nonneg _) (sq_nonneg u))

private theorem integral_exp_half_div_sq_le_sub_f3 {a b : ℝ} (ha : 14 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, Real.exp (u / 2) / u ^ 2) ≤
      (2 * Real.exp (b / 2) / b ^ 2) * (1 + 4 / b + 24 / b ^ 2 + 672 / b ^ 3) -
        (2 * Real.exp (a / 2) / a ^ 2) * (1 + 4 / a + 24 / a ^ 2 + 672 / a ^ 3) := by
  let F : ℝ → ℝ := fun u ↦
    (2 * Real.exp (u / 2) / u ^ 2) * (1 + 4 / u + 24 / u ^ 2 + 672 / u ^ 3)
  let F' : ℝ → ℝ := fun u ↦ Real.exp (u / 2) / u ^ 2 * (1 + 480 / u ^ 3 - 6720 / u ^ 4)
  refine integral_exp_half_div_sq_le_sub_of_hasDerivAt (F := F) (F' := F') (by linarith) hab
    (fun u hu ↦ ?_) ?_ (fun u hu ↦ ?_)
  · have hu0 : u ≠ 0 := by linarith [hu.1]
    have h1 := ((hasDerivAt_exp_half u).const_mul 2).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
    have h2 := (((hasDerivAt_const u (1 : ℝ)).add
      ((hasDerivAt_const u 4).div (hasDerivAt_id u) hu0)).add
      ((hasDerivAt_const u 24).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0))).add
      ((hasDerivAt_const u 672).div (hasDerivAt_pow 3 u) (pow_ne_zero 3 hu0))
    refine (h1.mul h2).congr_deriv ?_
    simp only [F', Pi.add_apply, Pi.div_apply, id_eq]; field_simp [hu0]; ring
  · have hnz : ∀ u ∈ Icc a b, u ≠ 0 := fun _ hu ↦ by linarith [hu.1]
    exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
      (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2 (hnz u hu)).mul
      ((continuousOn_const.add (continuousOn_const.div (continuous_pow 3).continuousOn
        fun u hu ↦ pow_ne_zero 3 (hnz u hu))).sub
        (continuousOn_const.div (continuous_pow 4).continuousOn
          fun u hu ↦ pow_ne_zero 4 (hnz u hu)))
  · have hu14 : 14 ≤ u := ha.trans hu.1
    have hfac : 1 ≤ 1 + 480 / u ^ 3 - 6720 / u ^ 4 := by
      have : 6720 / u ^ 4 ≤ 480 / u ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : 0 < u ^ 3 := by positivity
        nlinarith
      linarith
    simpa [F'] using mul_le_mul_of_nonneg_left hfac (div_nonneg (Real.exp_nonneg _) (sq_nonneg u))

private theorem integral_exp_half_div_sq_le_sub_f4 {a b : ℝ} (ha : 22 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, Real.exp (u / 2) / u ^ 2) ≤
      (2 * Real.exp (b / 2) / b ^ 2) * (1 + 4 / b + 24 / b ^ 2 + 192 / b ^ 3 + 4224 / b ^ 4) -
        (2 * Real.exp (a / 2) / a ^ 2) *
          (1 + 4 / a + 24 / a ^ 2 + 192 / a ^ 3 + 4224 / a ^ 4) := by
  let F : ℝ → ℝ := fun u ↦
    (2 * Real.exp (u / 2) / u ^ 2) * (1 + 4 / u + 24 / u ^ 2 + 192 / u ^ 3 + 4224 / u ^ 4)
  let F' : ℝ → ℝ := fun u ↦ Real.exp (u / 2) / u ^ 2 * (1 + 2304 / u ^ 4 - 50688 / u ^ 5)
  refine integral_exp_half_div_sq_le_sub_of_hasDerivAt (F := F) (F' := F') (by linarith) hab
    (fun u hu ↦ ?_) ?_ (fun u hu ↦ ?_)
  · have hu0 : u ≠ 0 := by linarith [hu.1]
    have h1 := ((hasDerivAt_exp_half u).const_mul 2).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
    have h2 := ((((hasDerivAt_const u (1 : ℝ)).add
      ((hasDerivAt_const u 4).div (hasDerivAt_id u) hu0)).add
      ((hasDerivAt_const u 24).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0))).add
      ((hasDerivAt_const u 192).div (hasDerivAt_pow 3 u) (pow_ne_zero 3 hu0))).add
      ((hasDerivAt_const u 4224).div (hasDerivAt_pow 4 u) (pow_ne_zero 4 hu0))
    refine (h1.mul h2).congr_deriv ?_
    simp only [F', Pi.add_apply, Pi.div_apply, id_eq]; field_simp [hu0]; ring
  · have hnz : ∀ u ∈ Icc a b, u ≠ 0 := fun _ hu ↦ by linarith [hu.1]
    exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
      (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2 (hnz u hu)).mul
      ((continuousOn_const.add (continuousOn_const.div (continuous_pow 4).continuousOn
        fun u hu ↦ pow_ne_zero 4 (hnz u hu))).sub
        (continuousOn_const.div (continuous_pow 5).continuousOn
          fun u hu ↦ pow_ne_zero 5 (hnz u hu)))
  · have hu22 : 22 ≤ u := ha.trans hu.1
    have hfac : 1 ≤ 1 + 2304 / u ^ 4 - 50688 / u ^ 5 := by
      have : 50688 / u ^ 5 ≤ 2304 / u ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : 0 < u ^ 4 := by positivity
        nlinarith
      linarith
    simpa [F'] using mul_le_mul_of_nonneg_left hfac (div_nonneg (Real.exp_nonneg _) (sq_nonneg u))

private theorem integral_inv_sqrt_mul_log_sq_twelve_pow_seven_le :
    (∫ t in (12 : ℝ)..(10 : ℝ) ^ 7, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √((10 : ℝ) ^ 7) / Real.log ((10 : ℝ) ^ 7) ^ 2) *
        (1 + 8 / Real.log ((10 : ℝ) ^ 7)) := by
  rw [integral_inv_sqrt_mul_log_sq_eq_exp_div_sq (by norm_num) (by norm_num)]
  set u := Real.log ((10 : ℝ) ^ 7) with hu_def
  have hu_eq : u = 7 * Real.log 10 := by rw [hu_def, Real.log_pow]; norm_num
  have hu_lo : (16.11809 : ℝ) ≤ u := by linarith [le_log_ten]
  have hu_hi : u ≤ 16.11810 := by linarith [log_ten_le]
  have hlog12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_half_div_sq hlog12 (by norm_num))
    (intervalIntegrable_exp_half_div_sq (a := 12) (b := 14) (by norm_num) (by norm_num))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_half_div_sq hlog12 (by norm_num))
    (intervalIntegrable_exp_half_div_sq (a := 14) (b := u) (by norm_num) (by linarith))
  have hp1 := integral_exp_half_div_sq_log_twelve_twelve_le
  have hp2 := integral_exp_half_div_sq_le_sub_f2 (a := 12) (b := 14) le_rfl (by norm_num)
  have hp3 := integral_exp_half_div_sq_le_sub_f3 (a := 14) (b := u) le_rfl (by linarith)
  have hexp_u : Real.exp (u / 2) = √((10 : ℝ) ^ 7) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), hu_def]; ring_nf
  have hs_lo : (3162.277 : ℝ) ≤ √((10 : ℝ) ^ 7) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
  have hs_hi : √((10 : ℝ) ^ 7) ≤ 3162.278 := by rw [Real.sqrt_le_iff]; norm_num
  have he6_lo := le_exp_nat 6
  have he7_lo := le_exp_nat 7
  have he7_hi := exp_nat_le 7
  have hF3_u : (2 * Real.exp (u / 2) / u ^ 2) * (1 + 4 / u + 24 / u ^ 2 + 672 / u ^ 3) ≤
      (2 * 3162.278 / 16.11809 ^ 2) *
        (1 + 4 / 16.11809 + 24 / 16.11809 ^ 2 + 672 / 16.11809 ^ 3) := by rw [hexp_u]; gcongr
  have hG8 : (2 * 3162.277 / 16.11810 ^ 2) * (1 + 8 / 16.11810) ≤
      (2 * √((10 : ℝ) ^ 7) / u ^ 2) * (1 + 8 / u) := by gcongr
  norm_num at he6_lo he7_lo he7_hi hp2 hp3 hF3_u hG8
  linarith

private theorem integral_inv_sqrt_mul_log_sq_twelve_pow_fifteen_le :
    (∫ t in (12 : ℝ)..(10 : ℝ) ^ 15, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √((10 : ℝ) ^ 15) / Real.log ((10 : ℝ) ^ 15) ^ 2) *
        (1 + 5 / Real.log ((10 : ℝ) ^ 15)) := by
  rw [integral_inv_sqrt_mul_log_sq_eq_exp_div_sq (by norm_num) (by norm_num)]
  set u := Real.log ((10 : ℝ) ^ 15) with hu_def
  have hu_eq : u = 15 * Real.log 10 := by rw [hu_def, Real.log_pow]; norm_num
  have hu_lo : (34.53877 : ℝ) ≤ u := by linarith [le_log_ten]
  have hu_hi : u ≤ 34.53878 := by linarith [log_ten_le]
  have hlog12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_half_div_sq hlog12 (by norm_num))
    (intervalIntegrable_exp_half_div_sq (a := 12) (b := 22) (by norm_num) (by norm_num))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_half_div_sq hlog12 (by norm_num))
    (intervalIntegrable_exp_half_div_sq (a := 22) (b := u) (by norm_num) (by linarith))
  have hp1 := integral_exp_half_div_sq_log_twelve_twelve_le
  have hp2 := integral_exp_half_div_sq_le_sub_f2 (a := 12) (b := 22) le_rfl (by norm_num)
  have hp3 := integral_exp_half_div_sq_le_sub_f4 (a := 22) (b := u) le_rfl (by linarith)
  have hexp_u : Real.exp (u / 2) = √((10 : ℝ) ^ 15) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), hu_def]; ring_nf
  have hs_lo : (31622770 : ℝ) ≤ √((10 : ℝ) ^ 15) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
  have hs_hi : √((10 : ℝ) ^ 15) ≤ 31622780 := by rw [Real.sqrt_le_iff]; norm_num
  have he6_lo := le_exp_nat 6
  have he11_lo := le_exp_nat 11
  have he11_hi := exp_nat_le 11
  have hF4_u : (2 * Real.exp (u / 2) / u ^ 2) *
        (1 + 4 / u + 24 / u ^ 2 + 192 / u ^ 3 + 4224 / u ^ 4) ≤
      (2 * 31622780 / 34.53877 ^ 2) *
        (1 + 4 / 34.53877 + 24 / 34.53877 ^ 2 + 192 / 34.53877 ^ 3 + 4224 / 34.53877 ^ 4) := by
    rw [hexp_u]; gcongr
  have hG5 : (2 * 31622770 / 34.53878 ^ 2) * (1 + 5 / 34.53878) ≤
      (2 * √((10 : ℝ) ^ 15) / u ^ 2) * (1 + 5 / u) := by gcongr
  norm_num at he6_lo he11_lo he11_hi hp2 hp3 hF4_u hG5
  linarith

private theorem integral_inv_sqrt_mul_log_sq_le_of_le_left {a₁ a₂ x : ℝ} (ha₁ : 1 < a₁)
    (ha₁₂ : a₁ ≤ a₂) (hx : 1 < x) :
    (∫ t in a₂..x, (√t * Real.log t ^ 2)⁻¹) ≤ ∫ t in a₁..x, (√t * Real.log t ^ 2)⁻¹ := by
  have ha₂ : 1 < a₂ := ha₁.trans_le ha₁₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_sqrt_mul_log_sq ha₁ ha₂) (intervalIntegrable_inv_sqrt_mul_log_sq ha₂ hx)
  have hnonneg : 0 ≤ ∫ t in a₁..a₂, (√t * Real.log t ^ 2)⁻¹ :=
    intervalIntegral.integral_nonneg ha₁₂ fun _ _ ↦ by positivity
  linarith

/-- For `12 ≤ a` and `10⁷ ≤ x`,
`∫ t in a..x, (√t * log t ^ 2)⁻¹ ≤ (2 * √x / log x ^ 2) * (1 + 8 / log x)`. -/
theorem integral_inv_sqrt_mul_log_sq_le_eight {a x : ℝ} (ha : 12 ≤ a) (hx : (10 : ℝ) ^ 7 ≤ x) :
    (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √x / Real.log x ^ 2) * (1 + 8 / Real.log x) := by
  have hexp : Real.exp (6 * (8 : ℝ) / (8 - 4)) ≤ (10 : ℝ) ^ 7 := by
    have h12 := exp_nat_le 12
    norm_num at h12 ⊢
    linarith
  have h12 := integral_inv_sqrt_mul_log_sq_le_of_le (κ := 8) (a := 12) (x₀ := (10 : ℝ) ^ 7)
    (by norm_num) (by norm_num) hx hexp integral_inv_sqrt_mul_log_sq_twelve_pow_seven_le
  exact (integral_inv_sqrt_mul_log_sq_le_of_le_left (by norm_num) ha (by linarith)).trans h12

/-- For `12 ≤ a` and `10¹⁵ ≤ x`,
`∫ t in a..x, (√t * log t ^ 2)⁻¹ ≤ (2 * √x / log x ^ 2) * (1 + 5 / log x)`. -/
theorem integral_inv_sqrt_mul_log_sq_le_five {a x : ℝ} (ha : 12 ≤ a) (hx : (10 : ℝ) ^ 15 ≤ x) :
    (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √x / Real.log x ^ 2) * (1 + 5 / Real.log x) := by
  have hexp : Real.exp (6 * (5 : ℝ) / (5 - 4)) ≤ (10 : ℝ) ^ 15 := by
    have h30 := exp_nat_le 30
    norm_num at h30 ⊢
    linarith
  have h12 := integral_inv_sqrt_mul_log_sq_le_of_le (κ := 5) (a := 12) (x₀ := (10 : ℝ) ^ 15)
    (by norm_num) (by norm_num) hx hexp integral_inv_sqrt_mul_log_sq_twelve_pow_fifteen_le
  exact (integral_inv_sqrt_mul_log_sq_le_of_le_left (by norm_num) ha (by linarith)).trans h12

/-! ### Büthe's `√x`-normalised transfer -/

/-- **Exact lower form of Büthe's `√x`-normalised transfer.** If `1 < a ≤ x` and
`c ≤ (t - θ(t)) / √t` on `[a, x]`, then `(li x - π(x)) log x / √x` is bounded below by
`(x - θ(x)) / √x + c (∫ t in a..x, (√t log² t)⁻¹) log x / √x - A(a) log x / √x`,
where `A(a) = π(a) - li a + (a - θ(a)) / log a`. -/
theorem le_li_sub_primeCounting_mul_log_div_sqrt {a x c : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (hc : ∀ t ∈ Icc a x, c ≤ (t - θ t) / √t) :
    (x - θ x) / √x + c * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) * Real.log x / √x -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) * Real.log x / √x ≤
      (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x := by
  have hx : 1 < x := ha.trans_le hax
  have hint : c * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) ≤
      ∫ t in a..x, (t - θ t) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax
      ((intervalIntegrable_inv_sqrt_mul_log_sq ha hx).const_mul c) ?_ fun t ht ↦ ?_
    · exact (intervalIntegrable_div_mul_log_sq ha hx
        (intervalIntegrable_theta_sub_id a x)).neg.congr fun _ _ ↦ by simp only [Pi.neg_apply]; ring
    · have ht0 : 0 < t := zero_lt_one.trans (ha.trans_le ht.1)
      have h1 : c / (√t * Real.log t ^ 2) ≤ ((t - θ t) / √t) / (√t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (hc t ht) (by positivity)
      rw [div_eq_mul_inv] at h1
      refine h1.trans_eq ?_
      field_simp [(Real.sqrt_pos.mpr ht0).ne', (Real.log_pos (ha.trans_le ht.1)).ne']
      rw [Real.sq_sqrt ht0.le]; ring
  have hid := li_sub_primeCounting_eq ha hx
  have hfac : 0 ≤ Real.log x / √x := div_nonneg (Real.log_pos hx).le (Real.sqrt_nonneg x)
  have hmul : ((x - θ x) / Real.log x + c * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a)) * (Real.log x / √x) ≤
      (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right (by linarith) hfac
  refine le_trans (le_of_eq ?_) hmul
  field_simp [(Real.log_pos hx).ne', (Real.sqrt_pos.mpr (zero_lt_one.trans hx)).ne']

/-- **Exact upper form of Büthe's `√x`-normalised transfer.** If `1 < a ≤ x` and
`(t - θ(t)) / √t ≤ C` on `[a, x]`, then `(li x - π(x)) log x / √x` is bounded above by
`(x - θ(x)) / √x + C (∫ t in a..x, (√t log² t)⁻¹) log x / √x - A(a) log x / √x`,
where `A(a) = π(a) - li a + (a - θ(a)) / log a`. -/
theorem li_sub_primeCounting_mul_log_div_sqrt_le {a x C : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (hC : ∀ t ∈ Icc a x, (t - θ t) / √t ≤ C) :
    (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x ≤
      (x - θ x) / √x + C * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) * Real.log x / √x -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) * Real.log x / √x := by
  have hx : 1 < x := ha.trans_le hax
  have hint : (∫ t in a..x, (t - θ t) / (t * Real.log t ^ 2)) ≤
      C * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax ?_
      ((intervalIntegrable_inv_sqrt_mul_log_sq ha hx).const_mul C) fun t ht ↦ ?_
    · exact (intervalIntegrable_div_mul_log_sq ha hx
        (intervalIntegrable_theta_sub_id a x)).neg.congr fun _ _ ↦ by simp only [Pi.neg_apply]; ring
    · have ht0 : 0 < t := zero_lt_one.trans (ha.trans_le ht.1)
      have h1 : ((t - θ t) / √t) / (√t * Real.log t ^ 2) ≤ C / (√t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (hC t ht) (by positivity)
      rw [div_eq_mul_inv] at h1
      refine le_trans (le_of_eq ?_) h1
      field_simp [(Real.sqrt_pos.mpr ht0).ne', (Real.log_pos (ha.trans_le ht.1)).ne']
      rw [Real.sq_sqrt ht0.le]; ring
  have hid := li_sub_primeCounting_eq ha hx
  have hfac : 0 ≤ Real.log x / √x := div_nonneg (Real.log_pos hx).le (Real.sqrt_nonneg x)
  have hmul : (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x ≤
      ((x - θ x) / Real.log x + C * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a)) * (Real.log x / √x) := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right (by linarith) hfac
  refine hmul.trans (le_of_eq ?_)
  field_simp [(Real.log_pos hx).ne', (Real.sqrt_pos.mpr (zero_lt_one.trans hx)).ne']

private theorem le_li_sub_primeCounting_of_integral_le {a x c κ : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (hc0 : c ≤ 0) (hc : ∀ t ∈ Icc a x, c ≤ (t - θ t) / √t)
    (hJ : (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √x / Real.log x ^ 2) * (1 + κ / Real.log x)) :
    (x - θ x) / √x + (2 * c / Real.log x) * (1 + κ / Real.log x) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) * Real.log x / √x ≤
      (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x := by
  have hx1 : 1 < x := ha.trans_le hax
  have hbase := le_li_sub_primeCounting_mul_log_div_sqrt ha hax hc
  have hterm : (2 * c / Real.log x) * (1 + κ / Real.log x) ≤
      c * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) * Real.log x / √x := by
    have hfac := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hJ hc0) (Real.log_pos hx1).le)
      (Real.sqrt_nonneg x)
    refine le_trans (le_of_eq ?_) hfac
    field_simp [(Real.log_pos hx1).ne', (Real.sqrt_pos.mpr (zero_lt_one.trans hx1)).ne']
  linarith

private theorem li_sub_primeCounting_le_of_integral_le {a x C κ : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc a x, (t - θ t) / √t ≤ C)
    (hJ : (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) ≤
      (2 * √x / Real.log x ^ 2) * (1 + κ / Real.log x)) :
    (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x ≤
      (x - θ x) / √x + (2 * C / Real.log x) * (1 + κ / Real.log x) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) * Real.log x / √x := by
  have hx1 : 1 < x := ha.trans_le hax
  have hbase := li_sub_primeCounting_mul_log_div_sqrt_le ha hax hC
  have hterm : C * (∫ t in a..x, (√t * Real.log t ^ 2)⁻¹) * Real.log x / √x ≤
      (2 * C / Real.log x) * (1 + κ / Real.log x) := by
    have hfac := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hC0) (Real.log_pos hx1).le)
      (Real.sqrt_nonneg x)
    refine hfac.trans (le_of_eq ?_)
    field_simp [(Real.log_pos hx1).ne', (Real.sqrt_pos.mpr (zero_lt_one.trans hx1)).ne']
  linarith

/-- **Büthe's `√x`-normalised lower transfer (`x ≥ 10⁷`).** For `12 ≤ a ≤ x`, `10⁷ ≤ x`, and
`c ≤ 0` with `c ≤ (t - θ(t)) / √t` on `[a, x]`,
`(x - θ(x)) / √x + (2 c / log x) (1 + 8 / log x) - A(a) log x / √x ≤ (li x - π(x)) log x / √x`. -/
theorem le_li_sub_primeCounting_mul_log_div_sqrt_of_le_eight {a x c : ℝ} (ha : 12 ≤ a) (hax : a ≤ x)
    (hx : (10 : ℝ) ^ 7 ≤ x) (hc0 : c ≤ 0) (hc : ∀ t ∈ Icc a x, c ≤ (t - θ t) / √t) :
    (x - θ x) / √x + (2 * c / Real.log x) * (1 + 8 / Real.log x) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) * Real.log x / √x ≤
      (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x :=
  le_li_sub_primeCounting_of_integral_le (by linarith) hax hc0 hc
    (integral_inv_sqrt_mul_log_sq_le_eight ha hx)

/-- **Büthe's `√x`-normalised upper transfer (`x ≥ 10⁷`).** For `12 ≤ a ≤ x`, `10⁷ ≤ x`, and
`0 ≤ C` with `(t - θ(t)) / √t ≤ C` on `[a, x]`,
`(li x - π(x)) log x / √x ≤ (x - θ(x)) / √x + (2 C / log x) (1 + 8 / log x) - A(a) log x / √x`. -/
theorem li_sub_primeCounting_mul_log_div_sqrt_le_of_le_eight {a x C : ℝ} (ha : 12 ≤ a) (hax : a ≤ x)
    (hx : (10 : ℝ) ^ 7 ≤ x) (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc a x, (t - θ t) / √t ≤ C) :
    (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x ≤
      (x - θ x) / √x + (2 * C / Real.log x) * (1 + 8 / Real.log x) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) * Real.log x / √x :=
  li_sub_primeCounting_le_of_integral_le (by linarith) hax hC0 hC
    (integral_inv_sqrt_mul_log_sq_le_eight ha hx)

/-- **Büthe's `√x`-normalised lower transfer (`x ≥ 10¹⁵`).** For `12 ≤ a ≤ x`, `10¹⁵ ≤ x`, and
`c ≤ 0` with `c ≤ (t - θ(t)) / √t` on `[a, x]`,
`(x - θ(x)) / √x + (2 c / log x) (1 + 5 / log x) - A(a) log x / √x ≤ (li x - π(x)) log x / √x`. -/
theorem le_li_sub_primeCounting_mul_log_div_sqrt_of_le_five {a x c : ℝ} (ha : 12 ≤ a) (hax : a ≤ x)
    (hx : (10 : ℝ) ^ 15 ≤ x) (hc0 : c ≤ 0) (hc : ∀ t ∈ Icc a x, c ≤ (t - θ t) / √t) :
    (x - θ x) / √x + (2 * c / Real.log x) * (1 + 5 / Real.log x) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) * Real.log x / √x ≤
      (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x :=
  le_li_sub_primeCounting_of_integral_le (by linarith) hax hc0 hc
    (integral_inv_sqrt_mul_log_sq_le_five ha hx)

/-- **Büthe's `√x`-normalised upper transfer (`x ≥ 10¹⁵`).** For `12 ≤ a ≤ x`, `10¹⁵ ≤ x`, and
`0 ≤ C` with `(t - θ(t)) / √t ≤ C` on `[a, x]`,
`(li x - π(x)) log x / √x ≤ (x - θ(x)) / √x + (2 C / log x) (1 + 5 / log x) - A(a) log x / √x`. -/
theorem li_sub_primeCounting_mul_log_div_sqrt_le_of_le_five {a x C : ℝ} (ha : 12 ≤ a) (hax : a ≤ x)
    (hx : (10 : ℝ) ^ 15 ≤ x) (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc a x, (t - θ t) / √t ≤ C) :
    (li x - (π ⌊x⌋₊ : ℝ)) * Real.log x / √x ≤
      (x - θ x) / √x + (2 * C / Real.log x) * (1 + 5 / Real.log x) -
        ((π ⌊a⌋₊ : ℝ) - li a + (a - θ a) / Real.log a) * Real.log x / √x :=
  li_sub_primeCounting_le_of_integral_le (by linarith) hax hC0 hC
    (integral_inv_sqrt_mul_log_sq_le_five ha hx)

/-! ### Büthe's positivity transfer -/

private theorem eulerMascheroniConstant_gt : (0.545 : ℝ) < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 15
  rw [Real.eulerMascheroniSeq] at h
  have hlog16 : Real.log ((15 : ℕ) + 1 : ℝ) = 4 * Real.log 2 := by
    rw [show ((15 : ℕ) + 1 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hq : harmonic 15 = 1195757 / 360360 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  rw [hlog16, hq] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem one_lt_li_two : (1.012 : ℝ) < li 2 := by
  linarith [eulerMascheroniConstant_gt, TauCeti.Real.le_li_two_sub_eulerMascheroniConstant]

private theorem sub_div_log_le_li_sub {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b - a) / Real.log b ≤ li b - li a := by
  have hb : 1 < b := ha.trans_le hab
  rw [← integral_inv_log_eq_li_sub_li ha hb]
  have hint : (∫ _ in a..b, (Real.log b)⁻¹) ≤ ∫ t in a..b, (Real.log t)⁻¹ := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun t ht ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact (Real.continuousOn_log.mono fun (_ : ℝ) (ht : _ ∈ Icc a b) ↦
        (zero_lt_one.trans (ha.trans_le ht.1)).ne').inv₀ fun (_ : ℝ) (ht : _ ∈ Icc a b) ↦
          (Real.log_pos (ha.trans_le ht.1)).ne'
    · exact inv_anti₀ (Real.log_pos (ha.trans_le ht.1))
        (Real.log_le_log (zero_lt_one.trans (ha.trans_le ht.1)) ht.2)
  simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hint

private theorem log_lt_of_lt_sum_exp {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (n : ℕ)
    (h : x < ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℝ)) : Real.log x < y := by
  rw [Real.log_lt_iff_lt_exp hx]
  exact h.trans_le (Real.sum_le_exp_of_nonneg hy n)

private theorem two_lt_li_three : (2.01 : ℝ) < li 3 := by
  have h1 := sub_div_log_le_li_sub (a := 2) (b := 2.5) (by norm_num) (by norm_num)
  have h2 := sub_div_log_le_li_sub (a := 2.5) (b := 3) (by norm_num) (by norm_num)
  have hl25 : Real.log (2.5 : ℝ) < 0.92 := by
    refine log_lt_of_lt_sum_exp (by norm_num) (by norm_num) 5 ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hl3 : Real.log (3 : ℝ) < 1.10 := by
    refine log_lt_of_lt_sum_exp (by norm_num) (by norm_num) 6 ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hd1 : (0.5 : ℝ) / 0.92 ≤ (2.5 - 2) / Real.log 2.5 := by
    rw [show (2.5 - 2 : ℝ) = 0.5 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by norm_num)) hl25.le
  have hd2 : (0.5 : ℝ) / 1.10 ≤ (3 - 2.5) / Real.log 3 := by
    rw [show (3 - 2.5 : ℝ) = 0.5 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by norm_num)) hl3.le
  linarith [one_lt_li_two]

private theorem three_lt_li_five : (3.25 : ℝ) < li 5 := by
  have h := sub_div_log_le_li_sub (a := 3) (b := 5) (by norm_num) (by norm_num)
  have hl5 : Real.log (5 : ℝ) < 1.61 := by
    refine log_lt_of_lt_sum_exp (by norm_num) (by norm_num) 8 ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hd : (2 : ℝ) / 1.61 ≤ (5 - 3) / Real.log 5 := by
    rw [show (5 - 3 : ℝ) = 2 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by norm_num)) hl5.le
  linarith [two_lt_li_three]

private theorem four_lt_li_seven : (4.27 : ℝ) < li 7 := by
  have h := sub_div_log_le_li_sub (a := 5) (b := 7) (by norm_num) (by norm_num)
  have hl7 : Real.log (7 : ℝ) < 1.95 := by
    refine log_lt_of_lt_sum_exp (by norm_num) (by norm_num) 9 ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hd : (2 : ℝ) / 1.95 ≤ (7 - 5) / Real.log 7 := by
    rw [show (7 - 5 : ℝ) = 2 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by norm_num)) hl7.le
  linarith [three_lt_li_five]

private theorem li_ten_gt : (6.12 : ℝ) < li 10 := by
  have hlog10 : (2.3025 : ℝ) ≤ Real.log 10 := le_trans (by norm_num) le_log_ten
  rw [TauCeti.Real.li_def]
  have hloglog : (0.83 : ℝ) ≤ Real.log (Real.log 10) := by
    have h1 : (2.3025 : ℝ) = 2 * (1 - (-3025 / 20000)) := by norm_num
    have hlo := (abs_le.mp (TauCeti.abs_log_mul_one_sub_sub_le (c := (2 : ℝ))
      (u := (-3025 / 20000 : ℝ)) (by norm_num) (by norm_num) 4)).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hlo
    rw [← h1] at hlo
    norm_num at hlo
    linarith [Real.log_le_log (by norm_num) hlog10, Real.log_two_gt_d9]
  have hser : (4.75 : ℝ) ≤
      ∑' n : ℕ, Real.log 10 ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1).factorial : ℝ)) := by
    refine le_trans ?_ (TauCeti.tsum_pow_div_mul_factorial_mono hlog10)
    refine le_trans ?_
      (TauCeti.sum_range_le_tsum_pow_div_mul_factorial (y := (2.3025 : ℝ)) (by norm_num) 9)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  linarith [eulerMascheroniConstant_gt]

private theorem theta_ten_eq : θ 10 = Real.log 210 := by
  rw [theta_eq_log_primorial, show ⌊(10 : ℝ)⌋₊ = 10 by norm_num]
  have hp : primorial 10 = 210 := by decide
  rw [hp]; norm_num

private theorem butheConst_ten_neg :
    (π ⌊(10 : ℝ)⌋₊ : ℝ) - li 10 + (10 - θ 10) / Real.log 10 < 0 := by
  have hπ10 : π ⌊(10 : ℝ)⌋₊ = 4 := by rw [show ⌊(10 : ℝ)⌋₊ = 10 by norm_num]; decide
  have hlog210 : (5.34 : ℝ) ≤ Real.log 210 := by
    have h210 : (210 : ℝ) = 256 * (1 - 23 / 128) := by norm_num
    have hlog256 : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
    have hlo := (abs_le.mp (TauCeti.abs_log_mul_one_sub_sub_le (c := (256 : ℝ))
      (u := (23 / 128 : ℝ)) (by norm_num) (by norm_num) 4)).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hlo
    rw [← h210, hlog256] at hlo
    norm_num at hlo
    linarith [Real.log_two_gt_d9]
  have hlog10 : (2.3025 : ℝ) ≤ Real.log 10 := le_trans (by norm_num) le_log_ten
  have hterm : (10 - θ 10) / Real.log 10 ≤ (10 - 5.34) / 2.3025 := by
    rw [theta_ten_eq]
    exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) hlog10
  rw [hπ10]; norm_num at hterm; linarith [li_ten_gt]

private theorem primeCounting_lt_li_of_le_ten {x : ℝ} (hx : 3 / 2 ≤ x) (hx10 : x ≤ 10) :
    (π ⌊x⌋₊ : ℝ) < li x := by
  have hmono {a : ℝ} (ha : 1 < a) (hax : a ≤ x) : li a ≤ li x := by
    rcases eq_or_lt_of_le hax with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_li ha (ha.trans hlt) hlt).le
  have hπ_le {n : ℕ} (hn : ⌊x⌋₊ ≤ n) : (π ⌊x⌋₊ : ℝ) ≤ (π n : ℝ) :=
    Nat.cast_le.mpr (Nat.monotone_primeCounting hn)
  rcases lt_or_ge x 2 with h2 | h2
  · have hfl : ⌊x⌋₊ ≤ 1 :=
      Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).mpr (by norm_num; linarith))
    have hπ : π 1 = 0 := by decide
    have := hπ_le hfl; rw [hπ, Nat.cast_zero] at this
    linarith [TauCeti.Real.li_pos hx]
  rcases lt_or_ge x 3 with h3 | h3
  · have hfl : ⌊x⌋₊ ≤ 2 :=
      Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).mpr (by norm_num; linarith))
    have hπ : π 2 = 1 := by decide
    have := hπ_le hfl; rw [hπ, Nat.cast_one] at this
    linarith [one_lt_li_two, hmono (a := 2) (by norm_num) h2]
  rcases lt_or_ge x 5 with h5 | h5
  · have hfl : ⌊x⌋₊ ≤ 4 :=
      Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).mpr (by norm_num; linarith))
    have hπ : π 4 = 2 := by decide
    have := hπ_le hfl; rw [hπ, Nat.cast_ofNat] at this
    linarith [two_lt_li_three, hmono (a := 3) (by norm_num) h3]
  rcases lt_or_ge x 7 with h7 | h7
  · have hfl : ⌊x⌋₊ ≤ 6 :=
      Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).mpr (by norm_num; linarith))
    have hπ : π 6 = 3 := by decide
    have := hπ_le hfl; rw [hπ, Nat.cast_ofNat] at this
    linarith [three_lt_li_five, hmono (a := 5) (by norm_num) h5]
  have hfl : ⌊x⌋₊ ≤ 10 := Nat.floor_le_of_le (by norm_num; linarith)
  have hπ : π 10 = 4 := by decide
  have := hπ_le hfl; rw [hπ, Nat.cast_ofNat] at this
  linarith [four_lt_li_seven, hmono (a := 7) (by norm_num) h7]

/-- **Büthe's positivity transfer.** For every `x ≥ 3 / 2`, if `θ(t) ≤ t` on `(10, x]`, then
`π(x) < li x`. In particular `π(x) < li x` holds unconditionally on `[3 / 2, 10]`. -/
theorem primeCounting_lt_li_of_theta_le {x : ℝ} (hx : 3 / 2 ≤ x)
    (hθ : ∀ t ∈ Ioc (10 : ℝ) x, θ t ≤ t) : (π ⌊x⌋₊ : ℝ) < li x := by
  rcases le_or_gt x 10 with hx10 | hx10
  · exact primeCounting_lt_li_of_le_ten hx hx10
  have hθ10 : θ 10 ≤ 10 := by
    rw [theta_ten_eq, Real.log_le_iff_le_exp (by norm_num)]
    have := le_exp_nat 10; norm_num at this ⊢; linarith
  have hθ_Icc : ∀ t ∈ Icc (10 : ℝ) x, θ t ≤ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact hθ10
    · exact hθ t ⟨hlt, ht.2⟩
  have hid := li_sub_primeCounting_eq (a := 10) (x := x) (by norm_num) (by linarith)
  have hterm : 0 ≤ (x - θ x) / Real.log x :=
    div_nonneg (sub_nonneg.mpr (hθ x ⟨hx10, le_rfl⟩)) (Real.log_pos (by linarith)).le
  have hint : 0 ≤ ∫ t in (10 : ℝ)..x, (t - θ t) / (t * Real.log t ^ 2) :=
    intervalIntegral.integral_nonneg hx10.le fun t ht ↦ by
      have ht1 : 1 < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact div_nonneg (sub_nonneg.mpr (hθ_Icc t ht)) (by positivity)
  linarith [butheConst_ten_neg]

end Chebyshev
