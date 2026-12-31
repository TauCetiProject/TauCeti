/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.InvLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithmic integral

This file defines the offset logarithmic integral `Li x = ∫ t in 2..x, (log t)⁻¹` (used for
endpoints `x > 1`) and proves the prime-number-theorem normalisation `Li x ~ x / log x` as
`x → ∞`, together with its exact `n`-fold asymptotic expansion and elementary bounds for
`Li x - x / log x`.

The lower endpoint is `2` rather than `0`: the integrand `(log t)⁻¹` has a nonintegrable
singularity at `t = 1`. Whereas the unshifted `li x` is an ordinary Lebesgue integral for
`0 < x < 1` and takes a Cauchy principal-value representation of `(log t)⁻¹` for `x > 1`, choosing
`2` avoids the singularity on `(1, ∞)` and agrees with the endpoint used by the partial-summation
identities for prime counts, so the two can be combined without a shift of origin.

The asymptotic is proved from the exact identity
`Li x = x / log x - 2 / log 2 + ∫ t in 2..x, ((log t) ^ 2)⁻¹`,
the fundamental theorem of calculus applied to `t ↦ t / log t`, together with the estimate
`TauCeti.Real.tendsto_integral_inv_log_sq_mul_log_div_atTop` that the remaining integral is
`o (x / log x)` (from the general reciprocal-logarithm power bounds in
`TauCeti/Analysis/SpecialFunctions/Integrals/InvLog.lean`).

## Main declarations

* `TauCeti.Real.logIntegral` — the offset logarithmic integral.
* `TauCeti.Real.logIntegral_sub_logIntegral_eq_integral_inv_log` —
  `Li b - Li a = ∫ t in a..b, (log t)⁻¹` for `a, b > 1`.
* `TauCeti.Real.hasDerivAt_logIntegral`, `TauCeti.Real.deriv_logIntegral` —
  its derivative `(log x)⁻¹` for `x > 1`.
* `TauCeti.Real.le_logIntegral_sub_logIntegral` —
  `(b - a) / log b ≤ Li b - Li a` for `a, b > 1`.
* `TauCeti.Real.le_logIntegral` — the elementary lower bound `(x - 2) / log x ≤ Li x`
  for `x > 1`.
* `TauCeti.Real.logIntegral_le_sub_div_log_two` — the elementary upper bound
  `Li x ≤ (x - 2) / log 2` for `x > 1`.
* `TauCeti.Real.logIntegral_eq_div_log_sub_add`,
  `TauCeti.Real.logIntegral_eq_mul_sum_sub_mul_sum_add_mul_integral`,
  `TauCeti.Real.isBigO_logIntegral_sub_mul_sum` — the antiderivative identity, exact `n`-fold
  integration-by-parts expansion, and `O(x / log x ^ (n + 1))` asymptotic remainder for `Li`.
* `TauCeti.Real.logIntegral_isEquivalent_div_log` — `Li x ~ x / log x` at infinity, with the
  quotient form `TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop`.
* `TauCeti.Real.tendsto_div_div_log_of_isLittleO_logIntegral` — an `o (x / log x)` error
  relative to `δ Li x` gives `f x / (x / log x) → δ`.
* `TauCeti.Real.isLittleO_integral_div_mul_log_sq` — for `f` of at most linear growth,
  `∫ t in 2..x, f t / (t * log t ^ 2)` is `o (x / log x)`.
* `TauCeti.Real.integral_inv_log_sq_eq_logIntegral_sub_div_log_sub` — `∫ t in a..b, (log t ^ 2)⁻¹`
  is the increment of `x ↦ Li x - x / log x` from `a` to `b`.
* `TauCeti.Real.integral_div_mul_log_sq_eq_sub_add` — subtracting `δ t` from the integrand of
  `∫ t in a..b, F t / (t * log t ^ 2)` splits off `δ * ∫ t in a..b, (log t ^ 2)⁻¹`.
* `TauCeti.Real.sub_eq_div_log_sub_add_integral` — integration by parts against `1 / log t`: if
  `A′ = D` and `B′ = D / log`, then `B x - B u` is `A / log` between the endpoints plus
  `∫ t in u..x, A t / (t * log t ^ 2)`.
* `TauCeti.Real.integral_div_mul_log_sq_le_integral_div_log_sq`,
  `TauCeti.Real.neg_integral_div_log_sq_le_integral_div_mul_log_sq` — one-sided comparisons of
  `∫ t in a..b, f t / (t * log t ^ 2)` with `∫ t in a..b, g t / log t ^ 2` from `f t ≤ t g t` and
  `-(t g t) ≤ f t`.
* `TauCeti.Real.abs_integral_div_mul_log_sq_le_integral_div_log_sq`,
  `TauCeti.Real.abs_integral_div_mul_log_sq_le_mul`,
  `TauCeti.Real.abs_integral_div_mul_log_sq_le_sum` — explicit bounds: `|f t| ≤ t g t` on `[a, b]`
  bounds `|∫ t in a..b, f t / (t * log t ^ 2)|` by `∫ t in a..b, g t / log t ^ 2`, and linear bounds
  `|f t| ≤ c * t` or `|f t| ≤ c i * t` on the pieces of a partition bound it by increments of
  `x ↦ Li x - x / log x`.
* `TauCeti.Real.hasDerivAt_logIntegral_sub_div_log`,
  `TauCeti.Real.strictMonoOn_logIntegral_sub_div_log`,
  `TauCeti.Real.le_logIntegral_sub_div_log`, `TauCeti.Real.lt_logIntegral_sub_div_log`,
  `TauCeti.Real.logIntegral_sub_div_log_lt` — derivative, strict monotonicity on `(1, ∞)`, and
  elementary two-sided bounds for `Li x - x / log x` on `[2, ∞)`.

## Use in prime counting

These are the analytic inputs to the transfer `ϑ(x) ∼ δx ⟹ π(x) ∼ δ Li(x)`,
`TauCeti.primeCount_asymptotic_of_primeTheta` in
`TauCeti/NumberTheory/ArithmeticDirichletSeries/Transfer.lean` (where
`TauCeti.Real.isLittleO_integral_div_mul_log_sq` absorbs the integral produced by Abel
summation), and to the transfer of explicit bounds for `θ` to explicit bounds for `π - Li` in
`TauCeti/NumberTheory/Chebyshev/ThetaTransfer.lean`.

## References

* H. Davenport, *Multiplicative Number Theory*, Chapters 7 and 18.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapter I.
* A. Fiori, H. Kadiri, J. Swidinsky, *Sharper bounds for the error term in the prime number
  theorem*, Res. Number Theory 9 (2023), article 63, Lemma 19 (the bound on a partition).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology Nat

namespace TauCeti.Real

/-- The weight `t⁻¹ / log t ^ n` of integrals against powers of `1 / log` is continuous to the
right of `t = 1`. -/
theorem continuousOn_inv_div_log_pow (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ n) (Ioi 1) := by
  simpa only [div_eq_mul_inv] using
    ContinuousOn.fun_mul (continuousOn_inv₀.mono fun t (ht : t ∈ Ioi 1) ↦
      mem_compl_singleton_iff.mpr (zero_lt_one.trans ht).ne') (continuousOn_inv_log_pow n)

/-- The weight `(1 + log t) / (t log t)²`, the negated derivative of `1 / (t log t)`, is
continuous to the right of `t = 1`. -/
theorem continuousOn_one_add_log_div_sq :
    ContinuousOn (fun t : ℝ ↦ (1 + Real.log t) / (t * Real.log t) ^ 2) (Ioi 1) := by
  intro t ht
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  exact ((continuousAt_const.add (Real.continuousAt_log ht0)).div
    ((continuousAt_id.mul (Real.continuousAt_log ht0)).pow 2)
    (pow_ne_zero _ (mul_ne_zero ht0 hl))).continuousWithinAt

/-- The weight `(1 + log t) / (t log t)²` is interval integrable between endpoints `a, b > 1`. -/
theorem intervalIntegrable_one_add_log_div_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ (1 + Real.log t) / (t * Real.log t) ^ 2) volume a b :=
  (continuousOn_one_add_log_div_sq.mono (t := uIcc a b) fun _ ht ↦
    lt_of_lt_of_le (lt_min ha hb) ht.1).intervalIntegrable

/-- The weight `(√t log² t)⁻¹` is interval integrable between endpoints `a, b > 1`. -/
theorem intervalIntegrable_inv_sqrt_mul_log_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ (√t * Real.log t ^ 2)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  have ht1 : 1 < t := lt_of_lt_of_le (lt_min ha hb) ht.1
  have hpos : 0 < √t * Real.log t ^ 2 :=
    mul_pos (Real.sqrt_pos.mpr (zero_lt_one.trans ht1)) (pow_pos (Real.log_pos ht1) 2)
  exact (Real.continuous_sqrt.continuousAt.mul ((Real.continuousAt_log
    (zero_lt_one.trans ht1).ne').pow 2)).inv₀ hpos.ne' |>.continuousWithinAt

/-- For `t ≥ 0`, dividing by `t log² t` is dividing by `√t` and then by `√t log² t`:
`y / (t log² t) = (y / √t) (√t log² t)⁻¹`. -/
theorem div_mul_log_sq_eq_div_sqrt_mul_inv {t : ℝ} (y : ℝ) (ht : 0 ≤ t) :
    y / (t * Real.log t ^ 2) = y / √t * (√t * Real.log t ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, div_div, ← mul_assoc, Real.mul_self_sqrt ht]

/-! ### The logarithmic integral -/

/-- The **offset logarithmic integral** `Li x = ∫ t in 2..x, (log t)⁻¹`.

For endpoints `x > 1`, the lower endpoint `2` keeps the integration interval away from the
singularity of the integrand at `t = 1`; this is the function appearing in the prime number theorem
in the form `π x ~ Li x`. -/
noncomputable def logIntegral (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

/-- Defining equation of `TauCeti.Real.logIntegral`. -/
theorem logIntegral_def (x : ℝ) : logIntegral x = ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ := (rfl)

@[simp]
theorem logIntegral_two : logIntegral 2 = 0 := by
  rw [logIntegral_def, intervalIntegral.integral_same]

/-- An increment of the offset logarithmic integral equals the interval integral of `(log t)⁻¹`:
`Li b - Li a = ∫ t in a..b, (log t)⁻¹` for `1 < a` and `1 < b`. -/
theorem logIntegral_sub_logIntegral_eq_integral_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    logIntegral b - logIntegral a = ∫ t in a..b, (Real.log t)⁻¹ := by
  simpa only [logIntegral_def, pow_one] using
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv_log_pow 1 one_lt_two hb)
      (intervalIntegrable_inv_log_pow 1 one_lt_two ha)

/-- The offset logarithmic integral has derivative `(log x)⁻¹` to the right of `1`. -/
theorem hasDerivAt_logIntegral {x : ℝ} (hx : 1 < x) :
    HasDerivAt logIntegral (Real.log x)⁻¹ x := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 x := by
    simpa only [pow_one] using intervalIntegrable_inv_log_pow 1 one_lt_two hx
  simpa only [logIntegral] using! intervalIntegral.integral_hasDerivAt_right hint
    Real.measurable_log.inv.stronglyMeasurable.stronglyMeasurableAtFilter
    ((Real.continuousAt_log (zero_lt_one.trans hx).ne').inv₀ (Real.log_pos hx).ne')

/-- The derivative of the offset logarithmic integral is `(log x)⁻¹` to the right of `1`. -/
@[simp]
theorem deriv_logIntegral {x : ℝ} (hx : 1 < x) : deriv logIntegral x = (Real.log x)⁻¹ :=
  (hasDerivAt_logIntegral hx).deriv

/-- The offset logarithmic integral is differentiable on `(1, ∞)`. -/
theorem differentiableOn_logIntegral : DifferentiableOn ℝ logIntegral (Ioi 1) :=
  fun _ hx ↦ (hasDerivAt_logIntegral hx).differentiableAt.differentiableWithinAt

/-- The logarithmic integral is nonnegative from its base point on. -/
theorem logIntegral_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ logIntegral x := by
  rw [logIntegral_def]
  simpa using integral_inv_log_pow_nonneg 1 one_lt_two hx

/-- For `a, b > 1`, the change in the offset logarithmic integral from `a` to `b` is
at least `(b - a) / log b`. -/
theorem le_logIntegral_sub_logIntegral {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (b - a) / Real.log b ≤ logIntegral b - logIntegral a := by
  rw [logIntegral_sub_logIntegral_eq_integral_inv_log ha hb]
  rcases le_total a b with hab | hba
  · simpa only [pow_one] using le_integral_inv_log_pow 1 ha hab
  · rw [intervalIntegral.integral_symm, le_neg, ← neg_div, neg_sub]
    simpa only [pow_one] using integral_inv_log_pow_le 1 hb hba

/-- The elementary lower bound `(x - 2) / log x ≤ Li x` for `x > 1`, by monotonicity of the
logarithm. For `1 < x < 2` both sides are negative. -/
theorem le_logIntegral {x : ℝ} (hx : 1 < x) : (x - 2) / Real.log x ≤ logIntegral x := by
  simpa only [logIntegral_two, sub_zero] using le_logIntegral_sub_logIntegral one_lt_two hx

/-- The elementary upper bound `Li x ≤ (x - 2) / log 2` for `x > 1`, by monotonicity of the
logarithm. For `1 < x < 2` both sides are negative. -/
theorem logIntegral_le_sub_div_log_two {x : ℝ} (hx : 1 < x) :
    logIntegral x ≤ (x - 2) / Real.log 2 := by
  rw [logIntegral_def]
  rcases le_total 2 x with h | h
  · simpa using integral_inv_log_pow_le 1 one_lt_two h
  · rw [intervalIntegral.integral_symm, neg_le, ← neg_div, neg_sub]
    simpa using le_integral_inv_log_pow 1 hx h

/-! ### The asymptotic `Li x ~ x / log x` -/

/-- **The antiderivative identity for the logarithmic integral.** Integrating the derivative of
`t ↦ t / log t` from `2` to `x` writes `Li x` as `x / log x` plus a constant and a remainder
integral, which the asymptotic below shows is `o (x / log x)`. It holds for every `x > 1`. -/
theorem logIntegral_eq_div_log_sub_add {x : ℝ} (hx : 1 < x) :
    logIntegral x =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹ := by
  simpa only [logIntegral, pow_one, Nat.cast_one, one_mul] using
    integral_inv_log_pow_eq_sub_add 1 one_lt_two hx

/-- `∫ t in 2..x, (log t ^ 2)⁻¹` is `o (x / log x)`, derived from
`TauCeti.Real.isBigO_integral_inv_log_pow 2`. -/
theorem isLittleO_integral_inv_log_sq :
    (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
  have hinv : (fun x : ℝ ↦ (Real.log x)⁻¹) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
    (isLittleO_iff_tendsto' (Eventually.of_forall fun _ h ↦ absurd h one_ne_zero)).mpr <| by
      simpa only [Function.comp_apply, zero_div] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).div_const 1
  have hmul : (fun x : ℝ ↦ x / Real.log x ^ 2) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
    simpa [div_eq_mul_inv, pow_two, mul_assoc, mul_comm, mul_left_comm] using
      hinv.mul_isBigO (isBigO_refl (fun x : ℝ ↦ x / Real.log x) atTop)
  exact (isBigO_integral_inv_log_pow 2).trans_isLittleO hmul

/-- The remainder integral `∫ t in 2..x, (log t ^ 2)⁻¹` satisfies
`(∫ t in 2..x, (log t ^ 2)⁻¹) * log x / x → 0` as `x → ∞`. -/
theorem tendsto_integral_inv_log_sq_mul_log_div_atTop :
    Tendsto (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) * Real.log x / x)
      atTop (𝓝 0) :=
  isLittleO_integral_inv_log_sq.tendsto_div_nhds_zero.congr fun _ ↦ div_div_eq_mul_div _ _ _

/-- **The logarithmic integral is asymptotic to `x / log x`**, in quotient form. -/
theorem tendsto_logIntegral_mul_log_div_atTop :
    Tendsto (fun x : ℝ ↦ logIntegral x * Real.log x / x) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hmain : Tendsto (fun x : ℝ ↦ 1 - 2 / Real.log 2 * (Real.log x / x) +
      (∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) * Real.log x / x) atTop (𝓝 1) := by
    have hone : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (hone.sub (hlog.const_mul (2 / Real.log 2))).add
      tendsto_integral_inv_log_sq_mul_log_div_atTop
    simpa using h
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [logIntegral_eq_div_log_sub_add (by linarith)]
  field_simp

/-- **`Li x` is asymptotically equivalent to `x / log x`.** -/
theorem logIntegral_isEquivalent_div_log :
    logIntegral ~[atTop] fun x : ℝ ↦ x / Real.log x := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  · refine tendsto_logIntegral_mul_log_div_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x _
    rw [Pi.div_apply, div_div_eq_mul_div]

/-- An error of `o (x / log x)` relative to `δ Li x` gives the ratio limit `f x / (x / log x) → δ`,
since `Li x ~ x / log x`. -/
theorem tendsto_div_div_log_of_isLittleO_logIntegral {f : ℝ → ℝ} {δ : ℝ}
    (h : (fun x ↦ f x - δ * logIntegral x) =o[atTop] fun x : ℝ ↦ x / Real.log x) :
    Tendsto (fun x : ℝ ↦ f x / (x / Real.log x)) atTop (𝓝 δ) := by
  have h' : (fun x ↦ f x - δ * (x / Real.log x)) =o[atTop] fun x : ℝ ↦ x / Real.log x :=
    (h.add (logIntegral_isEquivalent_div_log.isLittleO.const_mul_left δ)).congr_left
      fun x ↦ by simp only [Pi.sub_apply]; ring
  exact (isLittleO_sub_mul_iff_tendsto_div (tendsto_div_log_atTop.eventually_ne_atTop 0)).mp h'

/-! ### A weighted remainder integral

The integral `∫ t in 2..x, f t / (t * log t ^ 2)` is what Abel summation leaves behind when a
logarithmically weighted counting function is converted into an unweighted one.  It is negligible
on the scale `x / log x` as soon as `f` grows at most linearly. -/

/-- The weight `(t * log t ^ 2)⁻¹` is continuous to the right of `1`, so it preserves interval
integrability there. -/
theorem intervalIntegrable_div_mul_log_sq {f : ℝ → ℝ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ f t / (t * Real.log t ^ 2)) volume a b := by
  simp_rw [div_eq_mul_inv]
  refine hf.mul_continuousOn fun t ht ↦ ?_
  have h1 : 1 < t := ordConnected_Ioi.uIcc_subset ha hb ht
  have h0 : t ≠ 0 := by linarith
  have hne : t * Real.log t ^ 2 ≠ 0 :=
    (mul_pos (by linarith) (pow_pos (Real.log_pos h1) 2)).ne'
  fun_prop

/-- Dividing by `t * log t ^ 2` preserves and reflects interval integrability to the right
of `1`. -/
@[simp]
theorem intervalIntegrable_div_mul_log_sq_iff {f : ℝ → ℝ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t ↦ f t / (t * Real.log t ^ 2)) volume a b ↔
      IntervalIntegrable f volume a b := by
  refine ⟨fun hg ↦ ?_, intervalIntegrable_div_mul_log_sq ha hb⟩
  refine (hg.mul_continuousOn (g := fun t ↦ t * Real.log t ^ 2) ?_).congr_uIoo fun t ht ↦ ?_
  · have h1 : ∀ t ∈ Set.uIcc a b, 1 < t := fun t ht ↦ ordConnected_Ioi.uIcc_subset ha hb ht
    exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht ↦
      (by linarith [h1 t ht] : t ≠ 0)).pow 2)
  · have h1 : 1 < t := ordConnected_Ioi.uIcc_subset ha hb (Set.Ioo_subset_Icc_self ht)
    exact div_mul_cancel₀ _ (mul_pos (by linarith) (pow_pos (Real.log_pos h1) 2)).ne'

/-- If `f` is not interval integrable on an interval to the right of `1`, its integral against
`(t * log t ^ 2)⁻¹` on any containing interval is `0`, by the non-integrable integral convention. -/
theorem integral_div_mul_log_sq_eq_zero_of_not_intervalIntegrable {f : ℝ → ℝ} {a b a' b' : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hf : ¬ IntervalIntegrable f volume a b)
    (hsub : uIcc a b ⊆ uIcc a' b') :
    ∫ t in a'..b', f t / (t * Real.log t ^ 2) = 0 := by
  exact intervalIntegral.integral_undef fun hg ↦
    hf ((intervalIntegrable_div_mul_log_sq_iff ha hb).mp (hg.mono_set hsub))

/-- The weight `(log t ^ 2)⁻¹` is continuous to the right of `1`, so it preserves interval
integrability there. -/
theorem intervalIntegrable_div_log_sq {g : ℝ → ℝ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ g t / Real.log t ^ 2) volume a b := by
  simp_rw [div_eq_mul_inv]
  exact hg.mul_continuousOn ((continuousOn_inv_log_pow 2).mono (ordConnected_Ioi.uIcc_subset ha hb))

/-- Subtracting `δ t` from the integrand splits off `δ` times the remainder integral
`∫ t in a..b, (log t ^ 2)⁻¹` of the antiderivative identity. -/
theorem integral_div_mul_log_sq_eq_sub_add {F : ℝ → ℝ} (δ : ℝ) {a b : ℝ} (ha : 1 < a)
    (hb : 1 < b) (hF : IntervalIntegrable F volume a b) :
    ∫ t in a..b, F t / (t * Real.log t ^ 2) =
      (∫ t in a..b, (F t - δ * t) / (t * Real.log t ^ 2)) +
        δ * ∫ t in a..b, (Real.log t ^ 2)⁻¹ := by
  have hFδ : IntervalIntegrable (fun t ↦ F t - δ * t) volume a b :=
    hF.sub ((by fun_prop : Continuous fun t : ℝ ↦ δ * t).intervalIntegrable a b)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (intervalIntegrable_div_mul_log_sq ha hb hFδ)
    ((intervalIntegrable_inv_log_pow 2 ha hb).const_mul δ)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht1 : 1 < t := ordConnected_Ioi.uIcc_subset ha hb ht
  have ht0 : t ≠ 0 := by linarith
  have hlt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  field_simp
  ring

/-- **Integration by parts against `1 / log t`.** Let `A` and `B` be primitives of a density `D`
and of `D / log` on the interior of the interval between `u > 1` and `x > 1`, continuous on the
closed interval. Then the increment `B x - B u` is `A / log` evaluated between the endpoints, plus
`∫ t in u..x, A t / (t * log t ^ 2)`. The hypotheses already make this last integrand interval
integrable, so callers need not supply integrability of either `D` or `D / log`. -/
theorem sub_eq_div_log_sub_add_integral {A B D : ℝ → ℝ} {u x : ℝ} (hu : 1 < u) (hx : 1 < x)
    (hAc : ContinuousOn A (uIcc u x)) (hBc : ContinuousOn B (uIcc u x))
    (hA : ∀ t ∈ Ioo (min u x) (max u x), HasDerivAt A (D t) t)
    (hB : ∀ t ∈ Ioo (min u x) (max u x), HasDerivAt B (D t / Real.log t) t) :
    B x - B u = A x / Real.log x - A u / Real.log u +
      ∫ t in u..x, A t / (t * Real.log t ^ 2) := by
  have hsub : uIcc u x ⊆ Ioi 1 := ordConnected_Ioi.uIcc_subset hu hx
  have hint := intervalIntegrable_div_mul_log_sq hu hx hAc.intervalIntegrable
  have hcont : ContinuousOn (fun t ↦ B t - A t / Real.log t) (uIcc u x) :=
    hBc.sub (hAc.div (Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans (hsub ht)).ne')
      fun t ht ↦ (Real.log_pos (hsub ht)).ne')
  have hder (t : ℝ) (ht : t ∈ Ioo (min u x) (max u x)) :
      HasDerivWithinAt (fun t ↦ B t - A t / Real.log t) (A t / (t * Real.log t ^ 2)) (Ioi t) t := by
    have ht₁ : 1 < t := hsub (Ioo_subset_Icc_self ht)
    have hmul : HasDerivAt (fun t ↦ A t / Real.log t)
        (D t / Real.log t - A t / (t * Real.log t ^ 2)) t := by
      simpa only [div_eq_mul_inv, mul_inv, neg_mul, mul_neg, mul_assoc, ← sub_eq_add_neg] using
        (hA t ht).fun_mul (Real.hasDerivAt_inv_log (by linarith : t ≠ 0) ht₁.ne'
          (by linarith : t ≠ -1))
    simpa only [sub_sub_cancel] using ((hB t ht).fun_sub hmul).hasDerivWithinAt
  linarith [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hder hint]

/-- **Comparison of weighted integrals.**  If `f t ≤ t g t` on `[a, b]` with `1 < a ≤ b`, then
`∫ t in a..b, f t / (t log² t) ≤ ∫ t in a..b, g t / log² t`. -/
theorem integral_div_mul_log_sq_le_integral_div_log_sq {f g : ℝ → ℝ} {a b : ℝ} (ha : 1 < a)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ Icc a b, f t ≤ t * g t) :
    ∫ t in a..b, f t / (t * Real.log t ^ 2) ≤ ∫ t in a..b, g t / Real.log t ^ 2 := by
  have hb : 1 < b := ha.trans_le hab
  refine intervalIntegral.integral_mono_on hab (intervalIntegrable_div_mul_log_sq ha hb hf)
    (intervalIntegrable_div_log_sq ha hb hg) fun t ht ↦ ?_
  have ht1 : 1 < t := ha.trans_le ht.1
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hL : 0 < Real.log t ^ 2 := pow_pos (Real.log_pos ht1) 2
  calc f t / (t * Real.log t ^ 2) ≤ t * g t / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (h t ht) (mul_pos ht0 hL).le
    _ = g t / Real.log t ^ 2 := mul_div_mul_left _ _ ht0.ne'

/-- **Lower comparison of weighted integrals.**  If `-(t g t) ≤ f t` on `[a, b]` with
`1 < a ≤ b`, then `-∫ t in a..b, g t / log² t ≤ ∫ t in a..b, f t / (t log² t)`. -/
theorem neg_integral_div_log_sq_le_integral_div_mul_log_sq {f g : ℝ → ℝ} {a b : ℝ} (ha : 1 < a)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ Icc a b, -(t * g t) ≤ f t) :
    -∫ t in a..b, g t / Real.log t ^ 2 ≤ ∫ t in a..b, f t / (t * Real.log t ^ 2) := by
  have hneg := integral_div_mul_log_sq_le_integral_div_log_sq ha hab hf.neg hg
    fun t ht ↦ neg_le.mp (h t ht)
  simp only [Pi.neg_apply, neg_div, intervalIntegral.integral_neg] at hneg
  exact neg_le.mp hneg

/-- **Two-sided comparison of weighted integrals.**  If `|f t| ≤ t g t` on `[a, b]` with
`1 < a ≤ b` and `g` is interval integrable, then
`|∫ t in a..b, f t / (t log² t)| ≤ ∫ t in a..b, g t / log² t`.
No integrability of `f` is assumed: otherwise its weighted integral is `0`. -/
theorem abs_integral_div_mul_log_sq_le_integral_div_log_sq {f g : ℝ → ℝ} {a b : ℝ} (ha : 1 < a)
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ Icc a b, |f t| ≤ t * g t) :
    |∫ t in a..b, f t / (t * Real.log t ^ 2)| ≤ ∫ t in a..b, g t / Real.log t ^ 2 := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact abs_le.mpr ⟨neg_integral_div_log_sq_le_integral_div_mul_log_sq ha hab hf hg
      fun t ht ↦ (abs_le.mp (h t ht)).1, integral_div_mul_log_sq_le_integral_div_log_sq ha hab hf hg
      fun t ht ↦ (le_abs_self (f t)).trans (h t ht)⟩
  · rw [integral_div_mul_log_sq_eq_zero_of_not_intervalIntegrable ha (ha.trans_le hab) hf
      Subset.rfl, abs_zero]
    refine intervalIntegral.integral_nonneg hab fun t ht ↦ div_nonneg ?_ (sq_nonneg _)
    exact (mul_nonneg_iff_of_pos_left (zero_lt_one.trans (ha.trans_le ht.1))).mp
      ((abs_nonneg (f t)).trans (h t ht))

/-- Splitting at a cutoff `T` beyond which `|f t| ≤ c t`, the weighted integral of `f` is bounded
by its own initial segment plus `c` times the integral of `(log t ^ 2)⁻¹`. -/
private theorem abs_integral_div_mul_log_sq_le {f : ℝ → ℝ} {c T x : ℝ} (hT2 : 2 ≤ T) (hTx : T ≤ x)
    (hc0 : 0 ≤ c) (hf_int : ∀ y, 2 ≤ y → IntervalIntegrable f volume 2 y)
    (hbound : ∀ t, T ≤ t → |f t| ≤ c * t) :
    |∫ t in (2 : ℝ)..x, f t / (t * Real.log t ^ 2)| ≤
      |∫ t in (2 : ℝ)..T, f t / (t * Real.log t ^ 2)| +
        c * ∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹ := by
  have h2x : (2 : ℝ) ≤ x := hT2.trans hTx
  have hint : IntervalIntegrable f volume T x := (hf_int x h2x).mono_set <| by
    rw [uIcc_of_le hTx, uIcc_of_le h2x]; exact Icc_subset_Icc hT2 le_rfl
  have htail : |∫ t in T..x, f t / (t * Real.log t ^ 2)| ≤
      c * ∫ t in T..x, (Real.log t ^ 2)⁻¹ := by
    simpa only [div_eq_mul_inv, intervalIntegral.integral_const_mul] using
      abs_integral_div_mul_log_sq_le_integral_div_log_sq (g := fun _ ↦ c) (by linarith) hTx
        intervalIntegrable_const fun t ht ↦ (hbound t ht.1).trans_eq (mul_comm c t)
  have hJ : (∫ t in T..x, (Real.log t ^ 2)⁻¹) ≤ ∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹ := by
    linarith [integral_inv_log_pow_nonneg 2 one_lt_two hT2,
      intervalIntegral.integral_add_adjacent_intervals
        (a := (2 : ℝ)) (b := T) (c := x) (f := fun t : ℝ ↦ (Real.log t ^ 2)⁻¹)
        (intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith))
        (intervalIntegrable_inv_log_pow 2 (by linarith) (by linarith))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_mul_log_sq one_lt_two (by linarith) (hf_int T hT2))
    (intervalIntegrable_div_mul_log_sq (by linarith) (by linarith) hint)]
  calc |(∫ t in (2 : ℝ)..T, f t / (t * Real.log t ^ 2)) +
          ∫ t in T..x, f t / (t * Real.log t ^ 2)|
      ≤ |∫ t in (2 : ℝ)..T, f t / (t * Real.log t ^ 2)| +
          |∫ t in T..x, f t / (t * Real.log t ^ 2)| := abs_add_le _ _
    _ ≤ _ := by gcongr; exact htail.trans (mul_le_mul_of_nonneg_left hJ hc0)

/-- The case of `isLittleO_integral_div_mul_log_sq` where `f` is interval integrable above `2`. -/
private theorem isLittleO_integral_div_mul_log_sq_of_intervalIntegrable {f : ℝ → ℝ}
    (hf_int : ∀ x, 2 ≤ x → IntervalIntegrable f volume 2 x) (hf : f =O[atTop] id) :
    (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, f t / (t * Real.log t ^ 2)) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
  -- Choose a cutoff `T ≥ 2` beyond which `|f t| ≤ c * t`.
  obtain ⟨c, hc⟩ := hf.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hc.and (eventually_ge_atTop (2 : ℝ)))
  have hT2 : (2 : ℝ) ≤ T := (hT T le_rfl).2
  have hbound : ∀ t, T ≤ t → |f t| ≤ c * t := fun t ht ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)] using (hT t ht).1
  have hc0 : 0 ≤ c := by nlinarith [hbound T le_rfl, abs_nonneg (f T)]
  -- Both summands of `abs_integral_div_mul_log_sq_le` are `o (x / log x)`.
  have hconst := isLittleO_const_div_log |∫ t in (2 : ℝ)..T, f t / (t * Real.log t ^ 2)|
  have hrem : (fun x : ℝ ↦ c * ∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := isLittleO_integral_inv_log_sq.const_mul_left c
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop T, hconst.bound (half_pos hε), hrem.bound (half_pos hε)]
    with x hx h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg hc0 (integral_inv_log_pow_nonneg 2 one_lt_two (hT2.trans hx)))] at h2
  calc ‖∫ t in (2 : ℝ)..x, f t / (t * Real.log t ^ 2)‖
      = |∫ t in (2 : ℝ)..x, f t / (t * Real.log t ^ 2)| := Real.norm_eq_abs _
    _ ≤ _ := abs_integral_div_mul_log_sq_le hT2 hx hc0 hf_int hbound
    _ ≤ ε / 2 * ‖x / Real.log x‖ + ε / 2 * ‖x / Real.log x‖ := add_le_add h1 h2
    _ = ε * ‖x / Real.log x‖ := by ring

/-- **A linearly bounded integrand leaves a negligible remainder.**  If `f = O(x)`, then
`∫ t in 2..x, f t / (t * log t ^ 2)` is `o (x / log x)`. No integrability is assumed: if `f` is not
interval integrable on some `[2, x₀]`, then neither is `f / (t * log t ^ 2)` on any `[2, x]` with
`x₀ ≤ x`, so these integrals are `0` for large `x` by Mathlib's convention.

For the rational Chebyshev function this is `Chebyshev.integral_theta_div_log_sq_isLittleO`. -/
theorem isLittleO_integral_div_mul_log_sq {f : ℝ → ℝ} (hf : f =O[atTop] id) :
    (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, f t / (t * Real.log t ^ 2)) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
  by_cases hf_int : ∀ x, 2 ≤ x → IntervalIntegrable f volume 2 x
  · exact isLittleO_integral_div_mul_log_sq_of_intervalIntegrable hf_int hf
  · push Not at hf_int
    obtain ⟨x₀, hx₀, hnot⟩ := hf_int
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop x₀] with x hx
    refine (integral_div_mul_log_sq_eq_zero_of_not_intervalIntegrable one_lt_two
      (one_lt_two.trans_le hx₀) hnot ?_).symm
    rw [uIcc_of_le hx₀, uIcc_of_le (hx₀.trans hx)]
    exact Icc_subset_Icc le_rfl hx

/-! ### Explicit bounds for integrals against the weight `(t log² t)⁻¹` -/

/-- The remainder integral of the antiderivative identity between two points to the right of `1`:
`∫ t in a..b, (log t ^ 2)⁻¹` is the increment of `x ↦ Li x - x / log x` from `a` to `b`. -/
theorem integral_inv_log_sq_eq_logIntegral_sub_div_log_sub {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∫ t in a..b, (Real.log t ^ 2)⁻¹ =
      logIntegral b - b / Real.log b - (logIntegral a - a / Real.log a) := by
  have hparts := integral_inv_log_pow_eq_sub_add 1 ha hb
  norm_num only [pow_one, Nat.cast_one, one_mul] at hparts
  linarith [logIntegral_sub_logIntegral_eq_integral_inv_log ha hb]

/-- **A linear bound on one interval.**  If `|f t| ≤ c t` on `[a, b]` with `1 < a ≤ b`, then
`|∫ t in a..b, f t / (t log² t)|` is at most `c` times the increment of `x ↦ Li x - x / log x`
from `a` to `b`. No integrability of `f` is assumed: otherwise the integral is `0`. -/
theorem abs_integral_div_mul_log_sq_le_mul {f : ℝ → ℝ} {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, |f t| ≤ c * t) :
    |∫ t in a..b, f t / (t * Real.log t ^ 2)| ≤
      c * (logIntegral b - b / Real.log b - (logIntegral a - a / Real.log a)) := by
  have hbound := abs_integral_div_mul_log_sq_le_integral_div_log_sq (g := fun _ ↦ c) ha hab
    intervalIntegrable_const fun t ht ↦ (h t ht).trans_eq (mul_comm c t)
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at hbound
  rwa [integral_inv_log_sq_eq_logIntegral_sub_div_log_sub ha (ha.trans_le hab)] at hbound

/-- **Linear bounds on a partition.**  Let `s 0 ≤ s 1 ≤ ⋯ ≤ s N` with `1 < s 0`, and suppose
`|f t| ≤ c i * t` on each piece `[s i, s (i + 1)]`. Then `|∫ t in s 0..s N, f t / (t log² t)|` is
at most the sum over the pieces of `c i` times the increment of `x ↦ Li x - x / log x` across the
piece. No integrability of `f` is assumed: if it fails on a piece, the integral is `0`.

This is Lemma 19 of Fiori, Kadiri and Swidinsky. -/
theorem abs_integral_div_mul_log_sq_le_sum {f : ℝ → ℝ} {s c : ℕ → ℝ} {N : ℕ} (hs₀ : 1 < s 0)
    (hs : ∀ i < N, s i ≤ s (i + 1))
    (h : ∀ i < N, ∀ t ∈ Icc (s i) (s (i + 1)), |f t| ≤ c i * t) :
    |∫ t in s 0..s N, f t / (t * Real.log t ^ 2)| ≤
      ∑ i ∈ Finset.range N, c i * (logIntegral (s (i + 1)) - s (i + 1) / Real.log (s (i + 1)) -
        (logIntegral (s i) - s i / Real.log (s i))) := by
  have hmono : ∀ i j, i ≤ j → j ≤ N → s i ≤ s j := fun i j hij ↦ by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ j _ ih => exact fun hj ↦ (ih (by omega)).trans (hs j (by omega))
  have hs₁ : ∀ i ≤ N, 1 < s i := fun i hi ↦ hs₀.trans_le (hmono 0 i (by omega) hi)
  by_cases hf : ∀ i < N, IntervalIntegrable f volume (s i) (s (i + 1))
  · rw [← intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦
      intervalIntegrable_div_mul_log_sq (hs₁ i hi.le) (hs₁ (i + 1) hi) (hf i hi)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    exact abs_integral_div_mul_log_sq_le_mul (hs₁ i hi.le) (hs i hi) (h i hi)
  · -- If `f` is not integrable on a piece, the whole integral is `0`, and the right side is `≥ 0`.
    push Not at hf
    obtain ⟨i, hi, hnot⟩ := hf
    rw [integral_div_mul_log_sq_eq_zero_of_not_intervalIntegrable
      (hs₁ i hi.le) (hs₁ (i + 1) hi) hnot (by
        rw [uIcc_of_le (hs i hi), uIcc_of_le (hmono 0 N (Nat.zero_le N) le_rfl)]
        exact Icc_subset_Icc (hmono 0 i (Nat.zero_le i) hi.le) (hmono _ N hi le_rfl)), abs_zero]
    exact Finset.sum_nonneg fun i hi ↦ by
      rw [Finset.mem_range] at hi
      exact (abs_nonneg _).trans
        (abs_integral_div_mul_log_sq_le_mul (hs₁ i hi.le) (hs i hi) (h i hi))

/-! ### Offset asymptotic expansion and elementary bounds for `Li x - x / log x` -/

/-- Exact `n`-fold integration-by-parts expansion of `Li x` for every `n : ℕ` and `x > 1`. -/
theorem logIntegral_eq_mul_sum_sub_mul_sum_add_mul_integral (n : ℕ) {x : ℝ} (hx : 1 < x) :
    logIntegral x =
      (x / Real.log x) * (∑ k ∈ Finset.range n, (k ! : ℝ) / Real.log x ^ k) -
        (2 / Real.log 2) * (∑ k ∈ Finset.range n, (k ! : ℝ) / Real.log 2 ^ k) +
        (n ! : ℝ) * ∫ t in (2 : ℝ)..x, (Real.log t ^ (n + 1))⁻¹ := by
  induction n with
  | zero =>
      simp [logIntegral_def]
  | succ n ih =>
      rw [ih, integral_inv_log_pow_eq_sub_add (n + 1) one_lt_two hx,
        Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, mul_add,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hterm (y : ℝ) : (y / Real.log y) * ((n ! : ℝ) / Real.log y ^ n) =
          (n ! : ℝ) * (y / Real.log y ^ (n + 1)) := by
        rw [pow_succ']
        ring
      rw [hterm x, hterm 2]
      ring

/-- **Asymptotic expansion of `Li`**: for every `n : ℕ`,
`Li x - (x / log x) * ∑ k ∈ range n, k! / log x ^ k = O(x / log x ^ (n + 1))`. -/
theorem isBigO_logIntegral_sub_mul_sum (n : ℕ) :
    (fun x : ℝ ↦
      logIntegral x - (x / Real.log x) * ∑ k ∈ Finset.range n, (k ! : ℝ) / Real.log x ^ k)
      =O[atTop] fun x : ℝ ↦ x / Real.log x ^ (n + 1) := by
  have hconst := (Real.isLittleO_const_div_log_pow
    (-(2 / Real.log 2) * ∑ k ∈ Finset.range n, (k ! : ℝ) / Real.log 2 ^ k) (n + 1)).isBigO
  have hrem := (Real.isBigO_integral_inv_log_pow (n + 1)).const_mul_left (n ! : ℝ)
  refine (hconst.add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [logIntegral_eq_mul_sum_sub_mul_sum_add_mul_integral n hx]
  ring

/-- The derivative of `x ↦ Li x - x / log x` on `(1, ∞)` is `(log x ^ 2)⁻¹`. -/
theorem hasDerivAt_logIntegral_sub_div_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ logIntegral t - t / Real.log t) (Real.log x ^ 2)⁻¹ x := by
  have hd := (hasDerivAt_logIntegral hx).fun_sub
    (Real.hasDerivAt_div_log_pow 1 (Real.log_pos hx).ne')
  simpa only [pow_one, Nat.cast_one, one_mul, sub_sub_cancel] using hd

/-- `x ↦ Li x - x / log x` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_logIntegral_sub_div_log :
    StrictMonoOn (fun x : ℝ ↦ logIntegral x - x / Real.log x) (Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun x hx ↦ (hasDerivAt_logIntegral_sub_div_log hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_logIntegral_sub_div_log hx).deriv]
  exact inv_pos.mpr (pow_pos (Real.log_pos hx) 2)

/-- Lower bound `x / log x ^ 2 - 2 / log 2 - 2 / log 2 ^ 2 ≤ Li x - x / log x` for `x ≥ 2`. -/
theorem le_logIntegral_sub_div_log {x : ℝ} (hx : 2 ≤ x) :
    x / Real.log x ^ 2 - 2 / Real.log 2 - 2 / Real.log 2 ^ 2 ≤
      logIntegral x - x / Real.log x := by
  rw [logIntegral_eq_div_log_sub_add (by linarith),
    integral_inv_log_pow_eq_sub_add 2 one_lt_two (by linarith)]
  have hnn := integral_inv_log_pow_nonneg 3 one_lt_two hx
  norm_num
  linarith

/-- Strict lower bound `x / log x ^ 2 - 2 / log 2 - 2 / log 2 ^ 2 < Li x - x / log x` for
`x > 2`. -/
theorem lt_logIntegral_sub_div_log {x : ℝ} (hx : 2 < x) :
    x / Real.log x ^ 2 - 2 / Real.log 2 - 2 / Real.log 2 ^ 2 <
      logIntegral x - x / Real.log x := by
  rw [logIntegral_eq_div_log_sub_add (by linarith),
    integral_inv_log_pow_eq_sub_add 2 one_lt_two (by linarith)]
  have hpos : 0 < ∫ t in (2 : ℝ)..x, (Real.log t ^ 3)⁻¹ :=
    lt_of_lt_of_le (div_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 3))
      (le_integral_inv_log_pow 3 one_lt_two hx.le)
  norm_num
  linarith

/-- Strict upper bound for `Li x - x / log x` on `[2, ∞)`. -/
theorem logIntegral_sub_div_log_lt {x : ℝ} (hx : 2 ≤ x) :
    logIntegral x - x / Real.log x <
      x / Real.log x ^ 2 + 2 * Real.sqrt x / Real.log 2 ^ 3 + 16 * x / Real.log x ^ 3 -
        2 / Real.log 2 := by
  rw [logIntegral_eq_div_log_sub_add (by linarith)]
  have hb := Real.integral_inv_log_pow_lt_div_add 2 hx
  norm_num at hb ⊢
  have hdist : 2 * (Real.sqrt x / Real.log 2 ^ 3 + 8 * x / Real.log x ^ 3) =
      2 * Real.sqrt x / Real.log 2 ^ 3 + 16 * x / Real.log x ^ 3 := by ring
  linarith

/-- The logarithmic integral divided by its argument is interval integrable
between any two points strictly above one. -/
theorem intervalIntegrable_logIntegral_div {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t ↦ logIntegral t / t) volume a b := by
  have hs : uIcc a b ⊆ Ioi (1 : ℝ) := fun _ ht ↦ (lt_min ha hb).trans_le ht.1
  exact ((differentiableOn_logIntegral.continuousOn.mono hs).div continuousOn_id
    (fun _ ht ↦ (zero_lt_one.trans (hs ht)).ne')).intervalIntegrable

/-- An antiderivative of `Li(t)/t` on `(1, ∞)`, with either orientation. -/
theorem integral_logIntegral_div {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫ t in a..b, logIntegral t / t) =
      (logIntegral b * Real.log b - b) - (logIntegral a * Real.log a - a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ logIntegral t * Real.log t - t) ?_
    (intervalIntegrable_logIntegral_div ha hb)
  intro t ht
  have ht₁ : 1 < t := (lt_min ha hb).trans_le ht.1
  have h := ((hasDerivAt_logIntegral ht₁).mul
    (Real.hasDerivAt_log (zero_lt_one.trans ht₁).ne')).sub (hasDerivAt_id t)
  simpa only [inv_mul_cancel₀ (Real.log_pos ht₁).ne', add_sub_cancel_left,
    Pi.sub_def, Pi.mul_def, id_eq, div_eq_mul_inv] using h

end TauCeti.Real
