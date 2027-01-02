/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The sinc function: smoothness, nonnegativity and the scaled function `t ↦ t sinc (ω t)`

`sinc` is real analytic, hence smooth, since it is the slope `dslope sin 0` of the analytic
function `sin`. Away from the origin its derivative is `cos x / x - sin x / x²`
(`Real.hasDerivAt_sinc_of_ne_zero`). The quotient `cos x / sinc x` is analytic on `(-π, π)`
(`Real.analyticAt_cos_div_sinc`).

`sinc` is nonnegative on `[-π, π]`, complementing Mathlib's `Real.sinc_pos` on `(-π, π)`, is at
least `2 / π` on `[-π / 2, π / 2]` by Jordan's inequality (`Real.two_div_pi_le_sinc`), and its
square has the integrable majorant `2 / (1 + x²)` (`Real.sinc_sq_le_two_div_one_add_sq`). Near
zero it is quadratically close to one, `|sinc x - 1| ≤ x² / 6`, with `(1 - sinc x) / x² → 1 / 6`
(`Real.tendsto_one_sub_sinc_div_sq`), and it factors the remainder of the cosine,
`1 - cos x = (x² / 2) sinc (x / 2)²`. Conversely `1 - sinc x` is at least `min 1 (x²) / 14`
(`Real.min_one_sq_le_mul_one_sub_sinc`). Consequently `sinc x` is at least `23 / 24`
while `|x| ≤ 1 / 2` (`TauCeti.le_sinc_of_abs_le_half`). At the half-integers,
`|sinc (π (1 / 2 + m))| = (2 / π) |2 m + 1|⁻¹` (`Real.abs_sinc_pi_mul_one_half_add_intCast`), so
`sinc (π (1 / 2 + m)) ^ 2 = (2 / π) ^ 2 / (2 m + 1) ^ 2`
(`Real.sinc_pi_mul_one_half_add_intCast_sq`), and at the nonzero integers `sinc (π m) = 0`
(`Real.sinc_pi_mul_intCast`). The even powers decay like the inverse square,
`sinc x ^ (2m) ≤ x⁻²` for `m ≥ 1` (`Real.sinc_pow_two_mul_le_inv_sq`), and for `|u| < 1` and a
nonzero integer `r` the shift by `π r` gives
`sinc (π(u + r))^{2m} ≤ (|u| / (1 - |u|))^{2m} r⁻² sinc (πu)^{2m}`
(`Real.sinc_pi_mul_add_intCast_pow_le`); these are the aliasing estimates of B-spline windows.

Since `cos (π x / 2)` vanishes at `x = ±1`, `sin (π x / 2)² - 1 = -cos (π x / 2)²` is the product
of `x² - 1` with the continuous function `(π / 2)² sinc (π (1 - x) / 2) sinc (π (1 + x) / 2)`
(`Real.mul_self_sin_pi_mul_div_two_sub_one`).

For `ω ≠ 0` the function `t ↦ t sinc (ω t)` is `t ↦ sin (ω t) / ω`, and for `ω = 0` it is the
identity. Either way its derivative is `t ↦ cos (ω t)`, so it is the solution of
`f'' = -ω² f` with `f 0 = 0` and `f' 0 = 1`, uniformly in the frequency `ω`, including the
degenerate frequency `0`. Together with `t ↦ cos (ω t)` it satisfies the subtraction formulas of
`sin` and `cos` (`Real.sub_mul_sinc_sub_mul`, `Real.cos_sub_mul`), again for every `ω`. In
integral form, `∫ t in 0..u, cos (ω t) = u sinc (ω u)` (`Real.integral_cos_mul_eq_mul_sinc`).

For each frequency `a`, the function `t ↦ sin (a * t) / t` is interval-integrable because
it agrees almost everywhere with `t ↦ a * sinc (a * t)`, and so is its product with any
interval-integrable vector-valued function (`IntervalIntegrable.sin_mul_div_smul`). For any measure
on the line, the kernel also preserves integrability (`MeasureTheory.Integrable.sin_mul_div_smul`).
The scaled function `t ↦ sinc (ω t)` is smooth (`Real.contDiff_sinc_const_mul`), with continuous
derivative and primitives
(`Real.continuous_deriv_sinc_const_mul`, `Real.continuous_integral_sinc_const_mul`).

On `(0, π / 2]`, `1 / sin x ≤ 1 / x + π² / 24` (`Real.inv_sin_le_inv_add`), since
`1 - sinc x ≤ x² / 6` and `sinc x ≥ 2 / π` there; it bounds the Dirichlet kernel by its sinc
approximation.
-/

public section

open MeasureTheory

namespace Real

/-- The function `sinc` is real analytic at every point, including the origin. -/
@[fun_prop]
theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ sinc x := by
  simpa only [sinc_eq_dslope] using (analyticAt_sin (x := x)).dslope 0

/-- The quotient `cos t / sinc t` is analytic on `(-π, π)`, including at the origin. -/
theorem analyticAt_cos_div_sinc {t : ℝ} (ht : |t| < π) :
    AnalyticAt ℝ (fun u => cos u / sinc u) t :=
  analyticAt_cos.div (analyticAt_sinc t) (sinc_pos ht).ne'

/-- The function `sinc` is smooth, indeed analytic. -/
@[fun_prop]
theorem contDiff_sinc {n : WithTop ℕ∞} : ContDiff ℝ n sinc :=
  AnalyticOnNhd.contDiff fun x _ => analyticAt_sinc x

/-- The scaled function `t ↦ sinc (ω t)` is smooth, for every frequency `ω`. -/
theorem contDiff_sinc_const_mul (ω : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun t ↦ sinc (ω * t) := by
  fun_prop

/-- The derivative of the scaled function `t ↦ sinc (ω t)` is continuous. -/
theorem continuous_deriv_sinc_const_mul (ω : ℝ) : Continuous (deriv fun t ↦ sinc (ω * t)) :=
  (contDiff_sinc_const_mul ω (n := 1)).continuous_deriv le_rfl

/-- The primitives `t ↦ ∫ₐᵗ sinc (ω u) du` of the scaled function are continuous. -/
theorem continuous_integral_sinc_const_mul (ω a : ℝ) :
    Continuous fun t ↦ ∫ u in a..t, sinc (ω * u) :=
  intervalIntegral.continuous_primitive (fun _ _ ↦
    (contDiff_sinc_const_mul ω (n := 0)).continuous.intervalIntegrable _ _) a

/-- `x sinc x = sin x` for every real `x`, including `x = 0`. -/
@[simp]
theorem mul_sinc (x : ℝ) : x * sinc x = sin x := by
  simpa [sinc_eq_dslope] using sub_smul_dslope sin 0 x

/-- Away from the origin, the derivative of `sinc` is `cos x / x - sin x / x²`. -/
theorem hasDerivAt_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sinc (cos x / x - sin x / x ^ 2) x := by
  have hd : HasDerivAt (fun t : ℝ => sin t / t) (cos x / x - sin x / x ^ 2) x := by
    refine ((hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hx).congr_deriv ?_
    field_simp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with t ht
  exact sinc_of_ne_zero ht

/-- Away from the origin, `sinc` is strictly less than one. -/
theorem sinc_lt_one {x : ℝ} (hx : x ≠ 0) : sinc x < 1 := by
  refine (le_abs_self _).trans_lt ?_
  rw [sinc_of_ne_zero hx, abs_div, div_lt_one (abs_pos.mpr hx)]
  exact abs_sin_lt_abs hx

/-- Away from the origin, `1 - sinc x` is positive. -/
theorem one_sub_sinc_pos {x : ℝ} (hx : x ≠ 0) : 0 < 1 - sinc x :=
  sub_pos.2 (sinc_lt_one hx)

/-- The bound `sinc² x ≤ 2 / (1 + x²)`, from `sinc² ≤ 1` and `x² sinc² x = sin² x ≤ 1`. -/
theorem sinc_sq_le_two_div_one_add_sq (x : ℝ) : sinc x ^ 2 ≤ 2 / (1 + x ^ 2) := by
  have h1 : sinc x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one x)
  have h2 : (x * sinc x) ^ 2 ≤ 1 := by rw [mul_sinc]; exact sin_sq_le_one x
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- For `ω ≠ 0`, `t sinc (ω t) = sin (ω t) / ω`. -/
theorem mul_sinc_mul_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    t * sinc (ω * t) = sin (ω * t) / ω := by
  rw [eq_div_iff hω, ← mul_sinc]
  ring

/-- The function `t ↦ sin (a * t) / t` is integrable on every finite interval. -/
theorem intervalIntegrable_sin_mul_div (a x y : ℝ) :
    IntervalIntegrable (fun t ↦ sin (a * t) / t) volume x y := by
  have hcont : Continuous fun t : ℝ ↦ a * sinc (a * t) := by fun_prop
  refine (hcont.intervalIntegrable x y).congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  simpa only [mul_comm a t] using mul_sinc_mul_of_ne_zero (by simpa using ht) a

/-- Multiplication by the Dirichlet kernel `sin (T v) / v` preserves integrability
for any measure on the real line. -/
theorem _root_.MeasureTheory.Integrable.sin_mul_div_smul {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] [IsBoundedSMul ℝ E] {g : ℝ → E} {μ : Measure ℝ}
    (hg : Integrable g μ) (T : ℝ) :
    Integrable (fun v ↦ (sin (T * v) / v) • g v) μ := by
  refine hg.bdd_smul |T| (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine Filter.Eventually.of_forall fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_div]
  exact div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg _) (by rw [← abs_mul]; exact abs_sin_le_abs)

/-- The product of the Dirichlet kernel `sin (T v) / v` with an interval integrable function is
interval integrable. -/
theorem _root_.IntervalIntegrable.sin_mul_div_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a b : ℝ} (hg : IntervalIntegrable g volume a b) (T : ℝ) :
    IntervalIntegrable (fun v ↦ (sin (T * v) / v) • g v) volume a b := by
  refine (hg.continuousOn_smul (f := fun v ↦ T * sinc (T * v))
    (by fun_prop : Continuous fun v ↦ T * sinc (T * v)).continuousOn).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with v hv
  rw [mul_comm T v, ← mul_sinc_mul_of_ne_zero hv T]

/-- The derivative of `t ↦ t sinc (ω t)` is `cos (ω t)`, for every frequency `ω`. -/
theorem hasDerivAt_mul_sinc_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ s * sinc (ω * s)) (cos (ω * t)) t := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simpa using hasDerivAt_id' t
  · simp_rw [mul_sinc_mul_of_ne_zero hω]
    convert ((hasDerivAt_id' t).const_mul ω).sin.div_const ω using 1
    field_simp

/-- `∫ t in 0..u, cos (ω t) = u sinc (ω u)` for every frequency `ω`, including `ω = 0`. -/
theorem integral_cos_mul_eq_mul_sinc (ω u : ℝ) :
    ∫ t in 0..u, cos (ω * t) = u * sinc (ω * u) := by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_mul_sinc_mul ω t)
    ((by fun_prop : Continuous fun t ↦ cos (ω * t)).intervalIntegrable 0 u)

/-- `sin (π x / 2)² - 1 = (π / 2)² sinc (π (1 - x) / 2) sinc (π (1 + x) / 2) (x² - 1)`: the defect
`sin (π x / 2)² - 1` is a continuous function of `x` times `x² - 1`, because `cos (π x / 2)` is
both `sin (π (1 - x) / 2)` and `sin (π (1 + x) / 2)`. -/
theorem mul_self_sin_pi_mul_div_two_sub_one (x : ℝ) :
    sin (π * x / 2) * sin (π * x / 2) - 1 =
      (π / 2) ^ 2 * sinc (π * (1 - x) / 2) * sinc (π * (1 + x) / 2) * (x * x - 1) := by
  have h₁ : π * (1 - x) / 2 * sinc (π * (1 - x) / 2) = cos (π * x / 2) := by
    rw [mul_sinc, ← sin_pi_div_two_sub]; ring_nf
  have h₂ : π * (1 + x) / 2 * sinc (π * (1 + x) / 2) = cos (π * x / 2) := by
    rw [mul_sinc, ← sin_add_pi_div_two]; ring_nf
  linear_combination sin_sq_add_cos_sq (π * x / 2) +
    π * (1 + x) / 2 * sinc (π * (1 + x) / 2) * h₁ + cos (π * x / 2) * h₂

/-- The subtraction formula for `t ↦ t sinc (t a)`, which is `sin (t a) / a` for `a ≠ 0`:
`(t - s) sinc ((t - s) a) = t sinc (t a) cos (s a) - cos (t a) s sinc (s a)`. -/
theorem sub_mul_sinc_sub_mul (a s t : ℝ) :
    (t - s) * sinc ((t - s) * a) =
      t * sinc (t * a) * cos (s * a) - cos (t * a) * (s * sinc (s * a)) := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · rw [mul_comm (t - s) a, mul_comm t a, mul_comm s a, mul_sinc_mul_of_ne_zero h,
      mul_sinc_mul_of_ne_zero h, mul_sinc_mul_of_ne_zero h, mul_sub, sin_sub]
    ring

/-- The subtraction formula for `cos (t a)`, in terms of `t ↦ t sinc (t a)`:
`cos ((t - s) a) = cos (s a) cos (t a) + a² s sinc (s a) t sinc (t a)`. -/
theorem cos_sub_mul (a s t : ℝ) :
    cos ((t - s) * a) =
      cos (s * a) * cos (t * a) + s * sinc (s * a) * (t * sinc (t * a)) * a ^ 2 := by
  rw [sub_mul, cos_sub, ← mul_sinc (s * a), ← mul_sinc (t * a)]
  ring

/-- The function `sinc` is nonnegative on `[-π, π]`. -/
theorem sinc_nonneg {x : ℝ} (hx : |x| ≤ π) : 0 ≤ sinc x := by
  wlog hx₀ : 0 ≤ x generalizing x
  · rw [← sinc_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rcases hx₀.eq_or_lt with rfl | hx₀
  · simp
  rw [sinc_of_ne_zero hx₀.ne']
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx₀.le (abs_le.1 hx).2) hx₀.le

/-- **Jordan's inequality** in terms of `sinc`: `2 / π ≤ sinc x` whenever `|x| ≤ π / 2`. -/
theorem two_div_pi_le_sinc {x : ℝ} (hx : |x| ≤ π / 2) : 2 / π ≤ sinc x := by
  wlog hx₀ : 0 ≤ x generalizing x
  · rw [← sinc_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rcases hx₀.eq_or_lt with rfl | hx₀
  · rw [sinc_zero, div_le_one pi_pos]
    exact two_le_pi
  rw [sinc_of_ne_zero hx₀.ne', le_div_iff₀ hx₀]
  exact mul_le_sin hx₀.le ((le_abs_self x).trans hx)

/-- `|sinc x - 1| ≤ x² / 6` for every real `x`. -/
theorem abs_sinc_sub_one_le (x : ℝ) : |sinc x - 1| ≤ x ^ 2 / 6 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < |x| := abs_pos.2 hx
  rw [sinc_of_ne_zero hx, div_sub_one hx, abs_div, div_le_iff₀ hx', abs_sub_comm]
  calc |x - sin x| ≤ |x| ^ 3 / 6 := abs_sub_sin_le x
    _ = x ^ 2 / 6 * |x| := by rw [← sq_abs x]; ring

/-- `1 - sinc x` is bounded below by a multiple of `min 1 (x ^ 2)`: it is quadratic at the
origin and bounded away from zero off the interval `(-1, 1)`. -/
theorem min_one_sq_le_mul_one_sub_sinc (x : ℝ) : min 1 (x ^ 2) ≤ 14 * (1 - sinc x) := by
  -- Reduce to `y = |x|`, using that `sinc` and `min 1 (x ^ 2)` are even.
  have hy : sinc x = sinc |x| ∧ x ^ 2 = |x| ^ 2 := by
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, sinc_neg]
  rw [hy.1, hy.2]
  rcases (abs_nonneg x).eq_or_lt with h0 | hpos
  · simp [← h0]
  set y := |x|
  rw [sinc_of_ne_zero hpos.ne', ← mul_le_mul_iff_of_pos_right hpos,
    show 14 * (1 - sin y / y) * y = 14 * (y - sin y) by field_simp]
  have hsin1 : sin 1 ≤ 1 - 1 / 6 + 1 / 100 := by
    have := (abs_le.1 (sin_bound (x := 1) (by norm_num))).2
    norm_num at this ⊢
    linarith
  rcases le_total y 1 with hy1 | hy1
  · -- Near the origin, `y - sin y ≥ y ^ 3 / 6 - y ^ 5 / 100`.
    have hb := (abs_le.1 (sin_bound (x := y) (by rwa [abs_of_pos hpos]))).2
    rw [abs_of_pos hpos] at hb
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hy2]
    nlinarith [pow_pos hpos 3, mul_le_mul_of_nonneg_left hy2 (pow_pos hpos 3).le]
  · -- Off `(-1, 1)`, `y - sin y ≥ 1 - sin 1` and `y - sin y ≥ y - 1`.
    have hlip := (abs_le.1 (abs_sin_sub_sin_le y 1)).2
    rw [abs_of_nonneg (by linarith)] at hlip
    rw [min_eq_left (by nlinarith), one_mul]
    linarith [sin_le_one y]

/-- Near the origin, `1 - sinc x` is asymptotic to `x ^ 2 / 6`. -/
theorem tendsto_one_sub_sinc_div_sq :
    Filter.Tendsto (fun x ↦ (1 - sinc x) / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 6)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((((continuous_pow 2).div_const 100).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 one_pos)]
    with x (hx : x ≠ 0) hx1
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx1
  have hx0 : 0 < |x| := abs_pos.2 hx
  have hb := sin_bound hx1
  rw [sinc_of_ne_zero hx, Real.norm_eq_abs,
    show 1 - sin x / x = (x - sin x) / x by field_simp [hx],
    show (x - sin x) / x / x ^ 2 - 1 / 6 = -(sin x - (x - x ^ 3 / 6)) / x ^ 3 by
      field_simp [hx]; ring,
    abs_div, abs_neg, abs_pow, div_le_iff₀ (pow_pos hx0 3)]
  calc |sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 100 := hb
    _ = x ^ 2 / 100 * |x| ^ 3 := by rw [← sq_abs x]; ring

/-- `1 - cos x = (x² / 2) sinc (x / 2)²` for every real `x`. -/
theorem one_sub_cos_eq_sq_div_two_mul_sinc_sq (x : ℝ) :
    1 - cos x = x ^ 2 / 2 * sinc (x / 2) ^ 2 := by
  have h₁ := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h₁
  have h₂ := sin_sq_add_cos_sq (x / 2)
  rw [← mul_sinc (x / 2)] at h₂
  linear_combination -h₁ - 2 * h₂

/-- The scaled squared sinc as a cosine difference quotient. -/
theorem sq_mul_sinc_sq_eq {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    x ^ 2 * sinc (t * x / 2) ^ 2 = 2 / t ^ 2 * (1 - cos (t * x)) := by
  rw [one_sub_cos_eq_sq_div_two_mul_sinc_sq]
  field_simp [ht]

/-- At the half-integer points, `|sinc (π (1 / 2 + m))| = (2 / π) |2 m + 1|⁻¹`. -/
theorem abs_sinc_pi_mul_one_half_add_intCast (m : ℤ) :
    |sinc (π * (1 / 2 + m))| = 2 / π * |2 * (m : ℝ) + 1|⁻¹ := by
  have h2m : 2 * (m : ℝ) + 1 ≠ 0 := by
    have : 2 * m + 1 ≠ 0 := by omega
    exact_mod_cast this
  have hsin : sin (π / 2 * (2 * m + 1)) = (-1) ^ m := by
    rw [show π / 2 * (2 * m + 1) = π / 2 + m * π by ring, sin_add_int_mul_pi, sin_pi_div_two,
      mul_one]
  rw [show π * (1 / 2 + m) = π / 2 * (2 * m + 1) by ring,
    sinc_of_ne_zero (mul_ne_zero (by positivity) h2m), hsin]
  simp [abs_mul, abs_of_pos pi_pos, div_eq_mul_inv, mul_comm]

/-- At the half-integer points, `sinc (π (1 / 2 + m)) ^ 2 = (2 / π) ^ 2 / (2 m + 1) ^ 2`. -/
theorem sinc_pi_mul_one_half_add_intCast_sq (m : ℤ) :
    sinc (π * (1 / 2 + m)) ^ 2 = (2 / π) ^ 2 / (2 * (m : ℝ) + 1) ^ 2 := by
  rw [← sq_abs, abs_sinc_pi_mul_one_half_add_intCast, mul_pow, inv_pow, sq_abs, ← div_eq_mul_inv]

/-- `sinc` vanishes at the nonzero integer multiples of `π`. -/
theorem sinc_pi_mul_intCast {m : ℤ} (hm : m ≠ 0) : sinc (π * m) = 0 := by
  rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero (Int.cast_ne_zero.mpr hm)), mul_comm π,
    sin_int_mul_pi, zero_div]

/-- The even powers of `sinc` decay like the inverse square: `sinc x ^ (2m) ≤ x⁻²` for `m ≥ 1` and
`x ≠ 0`. -/
theorem sinc_pow_two_mul_le_inv_sq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    sinc x ^ (2 * m) ≤ (x ^ 2)⁻¹ := by
  have h1 : sinc x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one x)
  rw [pow_mul]
  refine (pow_le_of_le_one (sq_nonneg _) h1 (by omega)).trans ?_
  rw [sinc_of_ne_zero hx, div_pow, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (sin_sq_le_one x)

/-- **Aliasing of even powers of `sinc`.** For `|u| < 1`, a nonzero integer `r` and `m ≥ 1`, the
shifted value `sinc (π(u + r))^{2m}` is at most `(|u| / (1 - |u|))^{2m} r⁻²` times
`sinc (πu)^{2m}`. -/
theorem sinc_pi_mul_add_intCast_pow_le {u : ℝ} (hu : |u| < 1) {r : ℤ} (hr : r ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) :
    sinc (π * (u + r)) ^ (2 * m) ≤
      (|u| / (1 - |u|)) ^ (2 * m) * ((r : ℝ) ^ 2)⁻¹ * sinc (π * u) ^ (2 * m) := by
  have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
  have hev : Even (2 * m) := even_two_mul m
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [zero_add, sinc_pi_mul_intCast hr, abs_zero, zero_div, zero_pow (by omega), zero_mul,
      zero_mul]
  have hur : 0 < |u + r| := by
    refine abs_pos.2 fun h ↦ ?_
    have hru : (r : ℝ) = -u := by linarith
    have : |(r : ℝ)| = |u| := by rw [hru, abs_neg]
    linarith
  -- in absolute values, `|sinc (π(u + r))| = |sin (πu)| / (π|u + r|)`
  have hsinc (v : ℝ) (hv : v ≠ 0) : |sinc (π * v)| = |sin (π * v)| / (π * |v|) := by
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hv), abs_div, abs_mul, abs_of_pos pi_pos]
  have hsin : |sin (π * (u + r))| = |sin (π * u)| := by
    rw [mul_add, mul_comm π (r : ℝ), sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
  rw [← hev.pow_abs, ← hev.pow_abs (sinc (π * u)), hsinc _ (abs_pos.1 hur), hsinc _ hu0, hsin]
  -- the key inequality `(1 - |u|)|r| ≤ |u + r|`
  have hkey : (1 - |u|) * |(r : ℝ)| ≤ |u + r| := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) (-u)
    rw [sub_neg_eq_add, abs_neg, add_comm (r : ℝ)] at this
    nlinarith [abs_nonneg u]
  set S := |sin (π * u)|
  have hS : |u| / (1 - |u|) * (1 / |(r : ℝ)|) * (S / (π * |u|)) =
      S / (π * ((1 - |u|) * |(r : ℝ)|)) := by
    field_simp
  have hbase : S / (π * |u + r|) ≤ |u| / (1 - |u|) * (1 / |(r : ℝ)|) * (S / (π * |u|)) := by
    rw [hS]
    gcongr
  calc (S / (π * |u + r|)) ^ (2 * m)
      ≤ (|u| / (1 - |u|) * (1 / |(r : ℝ)|) * (S / (π * |u|))) ^ (2 * m) := by gcongr
    _ = (|u| / (1 - |u|)) ^ (2 * m) * (1 / |(r : ℝ)|) ^ (2 * m) * (S / (π * |u|)) ^ (2 * m) := by
        rw [mul_pow, mul_pow]
    _ ≤ (|u| / (1 - |u|)) ^ (2 * m) * ((r : ℝ) ^ 2)⁻¹ * (S / (π * |u|)) ^ (2 * m) := by
        gcongr
        rw [← sq_abs (r : ℝ), ← inv_pow, ← one_div]
        exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hr1 (by positivity))
          (by omega)

/-- On `(0, π / 2]`, `1 / sin x ≤ 1 / x + π² / 24`: the gap `(1 - sinc x) / (x sinc x)` is at most
`(x² / 6) / (2 x / π) ≤ π² / 24`. -/
theorem inv_sin_le_inv_add {x : ℝ} (hx₀ : 0 < x) (hx : x ≤ π / 2) :
    (sin x)⁻¹ ≤ x⁻¹ + π ^ 2 / 24 := by
  have hsinc : 2 / π ≤ sinc x := two_div_pi_le_sinc (by rwa [abs_of_pos hx₀])
  have hsub : 1 - sinc x ≤ x ^ 2 / 6 :=
    (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (abs_sinc_sub_one_le x))
  have hsinc₀ : 0 < sinc x := lt_of_lt_of_le (by positivity) hsinc
  rw [← mul_sinc x, inv_le_iff_one_le_mul₀' (by positivity)]
  have h₁ : x ^ 2 / 6 ≤ π ^ 2 / 24 * x * (2 / π) := by
    have : π ^ 2 / 24 * x * (2 / π) = π * x / 12 := by field_simp; ring
    rw [this]
    nlinarith [pi_pos]
  have h₂ : π ^ 2 / 24 * x * (2 / π) ≤ π ^ 2 / 24 * x * sinc x :=
    mul_le_mul_of_nonneg_left hsinc (by positivity)
  have h₃ : x * sinc x * (x⁻¹ + π ^ 2 / 24) = sinc x + π ^ 2 / 24 * x * sinc x := by
    field_simp
  rw [h₃]
  linarith

end Real

namespace TauCeti

open Real

/-- On `[-1 / 2, 1 / 2]`, `sinc x` is at least `23 / 24`, since `|sinc x - 1| ≤ x² / 6`. -/
theorem le_sinc_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : 23 / 24 ≤ sinc x := by
  have hsq : x ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (hx.trans (le_abs_self _))
  linarith [(abs_le.1 (abs_sinc_sub_one_le x)).1]

end TauCeti
