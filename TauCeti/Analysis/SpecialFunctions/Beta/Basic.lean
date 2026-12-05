/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Euler's beta integrals, in real-valued form

Mathlib defines Euler's beta function `ProbabilityTheory.beta` by the Gamma quotient, and proves
that it is the value of `Complex.betaIntegral`, the complex-valued interval integral of
`t ^ (a - 1) * (1 - t) ^ (b - 1)` over `[0, 1]`. This file records the real-variable facts about
the real-valued beta integrand `t ^ (a - 1) * (1 - t) ^ (b - 1)` that a real-analysis consumer
needs: its interval integrability between any two real points, the value `Β(a, b)` of its
integral over `[0, 1]`, the derivative of the kernel `t ^ a * (1 - t) ^ b` it primitivises, and
the splitting of the integrand that raises the second parameter by one. Two parameter identities
for `Β` itself — symmetry and the unit step in the first parameter — are recorded alongside.

It also records Euler's *second* beta integral, the half-line form
`∫ x in Ioi 0, x ^ (a - 1) * (1 + x) ^ (-(a + b)) = Β(a, b)`, together with its integrability
statement, and specialises it to the Cauchy-type kernel `(1 + x ^ 2) ^ (-s)` on the whole line.

These are the analytic prerequisites of
`TauCeti/Analysis/SpecialFunctions/IncompleteBeta/Basic.lean`;
`TauCeti/Probability/Distributions/Beta/Basic.lean` uses the beta integral for its moment formula,
and `TauCeti/Probability/Distributions/StudentT/Basic.lean` normalizes its density with the
`(1 + x ^ 2) ^ (-s)` form of the second integral.

## Main results

* `BoundedContinuousFunction.continuous_integral_rpow_mul_one_sub_rpow_mul` — the beta kernel
  integral against a bounded continuous function is continuous in the two positive shapes;
* `ProbabilityTheory.continuous_one_div_beta` — `1 / Β(a, b)` is continuous in the two positive
  shapes;
* `TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow` — interval integrability of the beta
  integrand between any two real points, and
  `TauCeti.intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg` — the same on `[0, 1]` for the
  weakly singular kernel `t ^ (-b) * (1 - t) ^ (-a)` with `a, b < 1`;
* `TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow` — interval integrability of a product
  of two power singularities `|x - p| ^ α * |x - q| ^ β` with exponents greater than `-1`;
* `TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff` — the sharp integrability criterion at both
  endpoints of the unit interval;
* `TauCeti.integral_rpow_mul_one_sub_rpow` — Euler's beta integral,
  `∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = Β(a, b)`;
* `TauCeti.integrableOn_Ioo_sub_rpow_mul_sub_rpow` and
  `TauCeti.integral_Ioo_sub_rpow_mul_sub_rpow` — the beta integral on an arbitrary interval,
  `∫ v in (c, w), (v - c) ^ (a - 1) * (w - v) ^ (b - 1) = Β(a, b) (w - c) ^ (a + b - 1)`,
  obtained by the affine substitution `v = c + (w - c) u`;
* `TauCeti.hasDerivAt_rpow_mul_one_sub_rpow` — the derivative of `t ^ a * (1 - t) ^ b`;
* `TauCeti.integral_rpow_mul_one_sub_rpow_add_one_right` — raising the second parameter by one
  splits the integral as a difference;
* `TauCeti.mul_beta_sub_add_one`, `TauCeti.mul_beta_sub` — the coefficient identities
  `p Β(p - s, s + 1) = Γ(s + 1) Γ(p - s) / Γ(p) = s Β(s, p - s)`;
* `TauCeti.gamma_add_one_mul_gamma_sub_div_gamma_pos` — positivity of that coefficient for
  `0 < s < p`;
* `TauCeti.intervalIntegrable_one_sub_rpow_rpow` and `TauCeti.integral_one_sub_rpow_rpow` — the
  power-substituted form `∫ t in 0..1, (1 - t ^ p) ^ (b - 1) = Β(p⁻¹, b) / p` of the beta
  integral, obtained by substituting `u = t ^ p`;
* `TauCeti.integrableOn_Ioo_one_sub_sq_rpow` and
  `TauCeti.integral_Ioo_one_sub_sq_rpow` — integrability and the value of the symmetric form
  `∫ x in (-1, 1), (1 - x²) ^ (a - 1) = Β(1/2, a)`;
* `TauCeti.integrableOn_rpow_mul_one_add_rpow_iff` and
  `TauCeti.integral_rpow_mul_one_add_rpow` — Euler's second beta integral and its sharp
  integrability criterion,
  `∫ x in Ioi 0, x ^ (a - 1) * (1 + x) ^ (-(a + b)) = Β(a, b)`;
* `TauCeti.integral_rpow_mul_one_add_sq_rpow` — the radial form
  `∫ y in Ioi 0, y ^ (s - 1) * (1 + y ^ 2) ^ (-r / 2) = Β(s / 2, (r - s) / 2) / 2` of the second
  integral, obtained by substituting `u = y ^ 2`;
* `TauCeti.integral_rpow_div_add` and `TauCeti.integrableOn_rpow_div_add` — the Mellin
  transform and integrability of `x ^ (s - 1) / (x + a)` for `0 < s < 1` and `0 < a`;
* `TauCeti.integral_rpow_neg_div_add` and `TauCeti.integrableOn_rpow_neg_div_add` — the same
  integral indexed by the exponent of the Stieltjes kernel,
  `∫ x in Ioi 0, x ^ (-s) / (x + a) = π / sin (π s) * a ^ (-s)`;
* `TauCeti.integral_rpow_div_one_add_sq` and `TauCeti.integral_rpow_div_sq_add_sq` — the Mellin
  transform `∫ y in Ioi 0, y ^ (s - 1) / (y ^ 2 + t ^ 2) = |t| ^ (s - 2) * π / (2 sin (π s / 2))`
  for `0 < s < 2` (and every real `t`, both sides being `0` at `t = 0`), by Euler's reflection
  formula, with
  `TauCeti.integrableOn_rpow_div_sq_add_sq` for its integrability;
* `TauCeti.integral_rpow_mul_div_sq_add_sq_sub_inv`,
  `TauCeti.integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq`, and
  `TauCeti.integral_mul_div_sq_add_sq_sub_div_one_add_sq` — the power-weighted integrals of the
  rational functions `y / (y ^ 2 + t ^ 2) - y⁻¹` and `t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)`,
  reduced to the Mellin transform above; at exponent one the second has the logarithmic value
  `-(t log |t|)`;
* `TauCeti.integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq` and
  `TauCeti.integral_mul_inv_add_sub_inv_add_div_one_add_sq` — the Mellin integrals of the rational
  sine-compensated Laplace transform `(x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)`, with a power formula
  for `a = 0` or `0 < α < 2` with `α ≠ 1`, and the logarithmic value `a * log a` at exponent one;
* `TauCeti.inv_sq_smul_rpow_mul_one_add_rpow` — the change-of-variables identity relating the first
  and second beta-integral kernels under the chart `u ↦ u / (1 - u)`;
* `TauCeti.integrable_one_add_sq_rpow`, `TauCeti.integral_one_add_sq_rpow`,
  `TauCeti.integrable_one_add_sq_div_rpow`, and `TauCeti.integral_one_add_sq_div_rpow` — the
  Cauchy-type kernel `(1 + x ^ 2 / ν) ^ (-s)` is integrable on the line for `0 < ν` and
  `1 / 2 < s`, with total mass `√ν * Β(1 / 2, s - 1 / 2)`;
* `TauCeti.integrable_sq_add_sq_rpow` and `TauCeti.integral_sq_add_sq_rpow` — the Cauchy-type
  kernel `(x ^ 2 + b ^ 2) ^ (-s)` is integrable on the line for `b ≠ 0` and `1 / 2 < s`, with
  total mass `|b| ^ (1 - 2 s) * Β(1 / 2, s - 1 / 2)`;
* `ProbabilityTheory.beta_comm` — symmetry of `Β`;
* `ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self` — Legendre's duplication
  formula as a relation between `Β(1/2, a)` and `Β(a, a)`;
* `ProbabilityTheory.beta_one_half_mul_beta_sub_one` — by the duplication formula,
  `Β(1/2, s - 1/2) Β(s - 1, s) = π / ((s - 1) 4 ^ (s - 1))` for `s > 1`;
* `ProbabilityTheory.beta_one_right_of_forall_ne`, `ProbabilityTheory.beta_one_left_of_forall_ne`
  — the values `Β(a, 1) = Β(1, a) = 1 / a` for `a` not a negative integer, with the simp forms
  `ProbabilityTheory.beta_one_right` and `ProbabilityTheory.beta_one_left` for `0 ≤ a`;
* `ProbabilityTheory.beta_add_one_left` — the unit step `Β(a + 1, b) = a / (a + b) * Β(a, b)`,
  and `ProbabilityTheory.beta_add_one_right`, the same step in the second parameter;
* `ProbabilityTheory.beta_add_one_sub_one_div` and `ProbabilityTheory.beta_add_two_sub_two_div` —
  the ratios `Β(a + 1, b - 1) / Β(a, b) = a / (b - 1)` and
  `Β(a + 2, b - 2) / Β(a, b) = a (a + 1) / ((b - 1) (b - 2))`;
* `ProbabilityTheory.beta_three_halves_three_halves` — the value `Β(3/2, 3/2) = π / 8`.
* `ProbabilityTheory.tendsto_natCast_mul_beta_atTop` — `n Β(n, s) → 0` along the natural numbers
  for `s > 1`;
* `ProbabilityTheory.natCast_mul_beta_natCast_inv_eq_choose` — the binomial coefficient
  `(m * Β(m, n))⁻¹ = (n + m - 1).choose m` at natural parameters with `m > 0`.

## Implementation notes

The proof of `TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow` transposes the argument of
Mathlib's `Complex.betaIntegral_convergent` and `Complex.betaIntegral_convergent_left` to the
real-valued setting: split `[0, 1]` at `1 / 2` and handle each endpoint singularity with
`intervalIntegral.intervalIntegrable_rpow'` against a factor that is continuous there, obtaining
the right half from the left one by the reflection `t ↦ 1 - t`; outside `[0, 1]` the factor
not being integrated is continuous, so the same lemma gives the remaining pieces. The proof of
`TauCeti.integral_rpow_mul_one_sub_rpow` adapts the normalization argument for
`ProbabilityTheory.betaMeasure` in Mathlib, `ProbabilityTheory.lintegral_betaPDF_eq_one`:
descend from `Complex.betaIntegral` by taking real parts.

The substitution `u = t ^ p` carries the open unit interval onto itself and is run through
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`, like the changes of variables below.

The chart `u ↦ u / (1 - u)` carries `(0, 1)` onto `(0, ∞)` and turns the first integrand into
the second; its substitution and integrability formulas come from `Analysis.Calculus.RealCharts`.
The chart `t ↦ √t` carries `(0, ∞)` onto itself and turns `(1 + x ^ 2) ^ (-s)` into the
second integrand with first parameter `1 / 2`, using
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`.
Full-line integrability is an instance of Mathlib's
`integrable_rpow_neg_one_add_norm_sq`, and the integral value folds the two halves of the line
together with `integral_comp_abs`. This symmetry identity is an equality of Bochner integrals
and does not assert integrability.

## References

* [NIST Digital Library of Mathematical Functions, §5.12](https://dlmf.nist.gov/5.12).
-/

public section

namespace TauCeti

open Filter MeasureTheory ProbabilityTheory Set

variable {a b x : ℝ}

/-- The integrand `t ^ (a - 1) * (1 - t) ^ (b - 1)` of Euler's beta integral is interval
integrable between any two real points when `0 < a` and `0 < b`. Outside `[0, 1]`, the factors
use Mathlib's `Real.rpow` convention for negative bases. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow (ha : 0 < a) (hb : 0 < b) {u v : ℝ} :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume u v := by
  -- only the singularity at `0` needs an argument; the one at `1` is its mirror image
  have half : ∀ p q : ℝ, 0 < p →
      IntervalIntegrable (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) volume 0 (1 / 2) := by
    intro p q hp
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have ht1 : t < 1 := by linarith [ht.2]
    exact sub_ne_zero_of_ne ht1.ne'
  have key : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 := by
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hright := (half b a hb).comp_sub_left 1
    simp only [sub_zero, sub_sub_cancel] at hright
    have hmul : (fun t : ℝ => (1 - t) ^ (b - 1) * t ^ (a - 1)) =
        fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      ext t
      rw [mul_comm]
    rw [hhalf, hmul] at hright
    exact (half a b ha).trans hright.symm
  have left (x : ℝ) (hx : x ≤ 0) :
      IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 x := by
    have h : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume x 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine (h.mul_continuousOn
      (ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_)).symm
    rw [uIcc_of_le hx] at ht
    linarith [ht.2]
  have right (x : ℝ) (hx : 1 ≤ x) :
      IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 1 x := by
    have h0 : IntervalIntegrable (fun t : ℝ => t ^ (b - 1)) volume (1 - 1) (1 - x) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h := h0.comp_sub_left 1
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    refine h.continuousOn_mul (g := fun t : ℝ => t ^ (a - 1))
      (ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_)
    rw [uIcc_of_le hx] at ht
    linarith [ht.1]
  have from_zero (x : ℝ) :
      IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 x := by
    rcases le_total x 0 with hx | hx
    · exact left x hx
    rcases le_total x 1 with hx1 | hx1
    · refine key.mono_set (uIcc_subset_uIcc left_mem_uIcc ?_)
      rw [uIcc_of_le zero_le_one]
      exact ⟨hx, hx1⟩
    · exact key.trans (right x hx1)
  exact (from_zero u).symm.trans (from_zero v)

/-- The weakly singular kernel `t ^ (-b) * (1 - t) ^ (-a)` with `a, b < 1` is integrable on
`[0, 1]`. It is the beta integrand with parameters `1 - b` and `1 - a`. -/
theorem intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg (ha : a < 1) (hb : b < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (-b) * (1 - t) ^ (-a)) volume 0 1 := by
  simpa only [sub_sub_cancel_left] using intervalIntegrable_rpow_mul_one_sub_rpow
    (sub_pos.2 hb) (sub_pos.2 ha)

/-- The product of two power singularities `|x - p| ^ α * |x - q| ^ β` is interval integrable
between `p < q` when both exponents are greater than `-1`. This reduces to Euler's beta integral. -/
private theorem intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow_of_lt {p q α β : ℝ} (hpq : p < q)
    (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (fun x : ℝ ↦ |x - p| ^ α * |x - q| ^ β) volume p q := by
  let L := q - p
  have hL : 0 < L := sub_pos.mpr hpq
  have hbeta : IntervalIntegrable (fun t : ℝ ↦ t ^ α * (1 - t) ^ β) volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      intervalIntegrable_rpow_mul_one_sub_rpow (a := α + 1) (b := β + 1)
        (by linarith) (by linarith) (u := 0) (v := 1)
  have hscaled : IntervalIntegrable
      (fun x : ℝ ↦ (x / L) ^ α * (1 - x / L) ^ β) volume 0 L := by
    have h := hbeta.comp_mul_right (c := L⁻¹)
    simpa [div_eq_mul_inv, hL.ne'] using h
  have hshifted : IntervalIntegrable
      (fun x : ℝ ↦ ((x - p) / L) ^ α * (1 - (x - p) / L) ^ β) volume p q := by
    have h := hscaled.comp_sub_right p
    simpa [L] using h
  refine (hshifted.const_mul (L ^ (α + β))).congr fun x hx ↦ ?_
  rw [uIoc_of_le hpq.le] at hx
  have hxp : 0 < x - p := sub_pos.mpr hx.1
  have hqx : 0 ≤ q - x := sub_nonneg.mpr hx.2
  have hone : 1 - (x - p) / L = (q - x) / L := by
    field_simp [hL.ne']
    ring
  rw [abs_of_pos hxp, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub, hone,
    Real.div_rpow hxp.le hL.le, Real.div_rpow hqx hL.le, div_eq_mul_inv]
  rw [Real.rpow_add hL]
  field_simp [(Real.rpow_pos_of_pos hL _).ne']

/-- The product of two power singularities `|x - p| ^ α * |x - q| ^ β` is interval integrable
between any two endpoints `p` and `q` when both exponents are greater than `-1`. -/
theorem intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow {p q α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (fun x : ℝ ↦ |x - p| ^ α * |x - q| ^ β) volume p q := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow_of_lt hpq hα hβ
  · exact IntervalIntegrable.refl
  · have h := (intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow_of_lt hqp hβ hα).symm
    simpa only [mul_comm] using h

/-- If the beta integrand is interval integrable on the unit interval, then its exponent at the
left endpoint is greater than `-1`. -/
private theorem pos_of_intervalIntegrable_rpow_mul_one_sub_rpow
    (h : IntervalIntegrable
      (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1) :
    0 < a := by
  have hhalf : IntervalIntegrable
      (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 (1 / 2) :=
    h.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by norm_num))
  have hg : ContinuousOn (fun t : ℝ => (1 - t) ^ (-(b - 1))) (uIcc 0 (1 / 2)) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun t ht => Or.inl (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      linarith [ht.2] : (1 : ℝ) - t ≠ 0)
  have hcancel := hhalf.mul_continuousOn hg
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 (1 / 2) :=
    hcancel.congr_uIoo fun t ht => by
      rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      dsimp only
      rw [mul_assoc, ← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]
  have ha := (intervalIntegral.integrableOn_Ioo_rpow_iff
      (by norm_num : (0 : ℝ) < 1 / 2)).1
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).1
      hpow)
  linarith

/-- The beta integrand is integrable on the open unit interval exactly when both parameters are
positive. This includes the sharp failure at either endpoint when the corresponding exponent is
at most `-1`. -/
theorem integrableOn_rpow_mul_one_sub_rpow_iff :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) ↔
      0 < a ∧ 0 < b := by
  constructor
  · intro h
    have hI : IntervalIntegrable
        (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h
    refine ⟨pos_of_intervalIntegrable_rpow_mul_one_sub_rpow hI, ?_⟩
    have hreflected := (hI.comp_sub_left 1).symm
    exact pos_of_intervalIntegrable_rpow_mul_one_sub_rpow (a := b) (b := a) (by
      simpa [sub_sub_cancel, mul_comm] using hreflected)
  · rintro ⟨ha, hb⟩
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)

/-- Euler's beta integral, in real-valued interval form: for positive parameters the integral of
`t ^ (a - 1) * (1 - t) ^ (b - 1)` over `[0, 1]` is `Β(a, b)`. -/
theorem integral_rpow_mul_one_sub_rpow (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = beta a b := by
  rw [beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ⟨ht0, ht1⟩ ↦ ?_
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
      Complex.re_mul_ofReal, Complex.ofReal_re]
    all_goals linarith
  · convert! Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1), IntegrableOn]

/-- The beta integrand on an arbitrary interval, `(v - c) ^ (a - 1) * (w - v) ^ (b - 1)`, is
integrable on `(c, w)` for positive parameters. -/
theorem integrableOn_Ioo_sub_rpow_mul_sub_rpow (ha : 0 < a) (hb : 0 < b) (c w : ℝ) :
    IntegrableOn (fun v : ℝ ↦ (v - c) ^ (a - 1) * (w - v) ^ (b - 1)) (Ioo c w) := by
  rcases lt_or_ge c w with hcw | hwc
  · refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcw.le).1
      (intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := c) (q := w)
        (by linarith : -1 < a - 1) (by linarith : -1 < b - 1))).congr_fun
      (fun v hv ↦ ?_) measurableSet_Ioo
    simp only
    rw [abs_of_pos (sub_pos.2 hv.1), abs_of_neg (sub_neg.2 hv.2), neg_sub]
  · simp [Ioo_eq_empty (not_lt.2 hwc)]

/-- Euler's beta integral on an arbitrary interval: for positive parameters and `c < w`,
`∫_c^w (v - c) ^ (a - 1) (w - v) ^ (b - 1) dv = Β(a, b) (w - c) ^ (a + b - 1)`. -/
theorem integral_Ioo_sub_rpow_mul_sub_rpow (ha : 0 < a) (hb : 0 < b) {c w : ℝ} (hcw : c < w) :
    ∫ v in Ioo c w, (v - c) ^ (a - 1) * (w - v) ^ (b - 1) = beta a b * (w - c) ^ (a + b - 1) := by
  have hL : 0 < w - c := sub_pos.2 hcw
  -- substitute `v = (w - c) u + c` to reduce to the unit interval
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun v ↦ (v - c) ^ (a - 1) * (w - v) ^ (b - 1)) hL.ne' c
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
  have hunit : ∫ u in (0 : ℝ)..1,
      ((w - c) * u + c - c) ^ (a - 1) * (w - ((w - c) * u + c)) ^ (b - 1) =
        (w - c) ^ (a - 1) * (w - c) ^ (b - 1) * beta a b := by
    rw [← integral_rpow_mul_one_sub_rpow ha hb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have h1 : (w - c) * u + c - c = (w - c) * u := by ring
    have h2 : w - ((w - c) * u + c) = (w - c) * (1 - u) := by ring
    simp only [h1, h2]
    rw [Real.mul_rpow hL.le hu.1, Real.mul_rpow hL.le (by linarith [hu.2])]
    ring
  rw [hunit, smul_eq_mul, ← Real.rpow_add hL] at h
  rw [eq_inv_mul_iff_mul_eq₀ hL.ne'] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcw.le, ← h,
    show a + b - 1 = a - 1 + (b - 1) + 1 by ring, Real.rpow_add_one hL.ne']
  ring

/-- The derivative of the kernel `t ^ a * (1 - t) ^ b` primitivised by the beta integrand. Each
endpoint has to be avoided only when the exponent that degenerates there is smaller than `1`:
`t ^ a` is differentiable at `0` as soon as `1 ≤ a`, and `(1 - t) ^ b` at `1` as soon as
`1 ≤ b`. -/
theorem hasDerivAt_rpow_mul_one_sub_rpow (a b : ℝ) {t : ℝ} (ht0 : t ≠ 0 ∨ 1 ≤ a)
    (ht1 : t ≠ 1 ∨ 1 ≤ b) :
    HasDerivAt (fun t : ℝ => t ^ a * (1 - t) ^ b)
      (a * (t ^ (a - 1) * (1 - t) ^ b) - b * (t ^ a * (1 - t) ^ (b - 1))) t := by
  have h1t : (1 : ℝ) - t ≠ 0 ∨ 1 ≤ b := ht1.imp_left fun ht => sub_ne_zero_of_ne (Ne.symm ht)
  have h₁ : HasDerivAt (fun t : ℝ => t ^ a) (a * t ^ (a - 1)) t :=
    Real.hasDerivAt_rpow_const ht0
  have h₂ : HasDerivAt (fun t : ℝ => (1 - t) ^ b) (b * (1 - t) ^ (b - 1) * (-1)) t :=
    (Real.hasDerivAt_rpow_const h1t).comp t ((hasDerivAt_id t).const_sub 1)
  refine (h₁.mul h₂).congr_deriv ?_
  ring

/-- Raising the second parameter of the beta integrand by one splits its integral as a
difference: the integrands agree at every point,
`t ^ (a - 1) * (1 - t) ^ b = t ^ (a - 1) * (1 - t) ^ (b - 1) - t ^ a * (1 - t) ^ (b - 1)`. -/
theorem integral_rpow_mul_one_sub_rpow_add_one_right (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ b =
      (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) -
        ∫ t in (0 : ℝ)..x, t ^ a * (1 - t) ^ (b - 1) := by
  have hI : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ b) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).mul_continuousOn
      ((Real.continuous_rpow_const hb.le).comp (continuous_const.sub continuous_id)).continuousOn
  have hJ : IntervalIntegrable (fun t : ℝ => t ^ a * (1 - t) ^ (b - 1)) volume 0 x := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (b - 1)) volume 1 (1 - x) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b - 1)
    simpa using (h1.comp_sub_left 1).continuousOn_mul
      (Real.continuous_rpow_const ha.le).continuousOn
  have hpt : ∀ t : ℝ, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      t ^ (a - 1) * (1 - t) ^ b + t ^ a * (1 - t) ^ (b - 1) := by
    intro t
    by_cases ht0 : t = 0
    · simp [ht0, Real.zero_rpow ha.ne']
    by_cases ht1 : t = 1
    · simp [ht1, Real.zero_rpow hb.ne']
    have h1t : (1 : ℝ) - t ≠ 0 := sub_ne_zero_of_ne (Ne.symm ht1)
    rw [Real.rpow_sub_one ht0 a, Real.rpow_sub_one h1t b]
    field_simp
    ring
  simp only [hpt]
  rw [intervalIntegral.integral_add hI hJ]
  ring

/-! ### The power substitution `u = t ^ p` -/

section PowerSubstitution

variable {p : ℝ}

/-- On the open unit interval, the power map `t ↦ t ^ p` has derivative `p * t ^ (p - 1)`. -/
private lemma hasDerivWithinAt_rpow_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) (Ioo 0 1) t :=
  (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt

/-- A nonzero real power is injective on the open unit interval. -/
private lemma injOn_rpow_Ioo (hp : 0 < p) : InjOn (fun t : ℝ => t ^ p) (Ioo 0 1) :=
  (Real.rpow_left_injOn hp.ne').mono fun _ ht => ht.1.le

/-- Under the substitution `u = t ^ p` the beta integrand with first parameter `p⁻¹` becomes
`p * (1 - t ^ p) ^ (b - 1)`. -/
private lemma abs_deriv_rpow_smul (hp : 0 < p) (b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |p * t ^ (p - 1)| • ((t ^ p) ^ (p⁻¹ - 1) * (1 - t ^ p) ^ (b - 1)) =
      p * (1 - t ^ p) ^ (b - 1) := by
  have ht0 : 0 < t := ht.1
  rw [smul_eq_mul, abs_of_nonneg (by positivity), ← Real.rpow_mul ht0.le, mul_sub,
    mul_inv_cancel₀ hp.ne', mul_one]
  have hcancel : t ^ (p - 1) * t ^ (1 - p) = 1 := by
    rw [← Real.rpow_add ht0, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  linear_combination p * (1 - t ^ p) ^ (b - 1) * hcancel

/-- The integrand `(1 - t ^ p) ^ (b - 1)` is interval integrable on `[0, 1]` for positive `p`
and `b`: the substitution `u = t ^ p` turns it into a multiple of the beta integrand with
parameters `p⁻¹` and `b`. -/
theorem intervalIntegrable_one_sub_rpow_rpow (hp : 0 < p) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ p) ^ (b - 1)) volume 0 1 := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ ht => hasDerivWithinAt_rpow_Ioo ht) (injOn_rpow_Ioo hp)
    (fun u : ℝ => u ^ (p⁻¹ - 1) * (1 - u) ^ (b - 1))).1 (by
      rw [Real.image_rpow_Ioo_zero_one hp]
      exact integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨inv_pos.2 hp, hb⟩)
  have h' : IntegrableOn (fun t : ℝ => p⁻¹ * (p * (1 - t ^ p) ^ (b - 1))) (Ioo 0 1) :=
    (h.congr_fun (fun _ ht => abs_deriv_rpow_smul hp b ht) measurableSet_Ioo).const_mul p⁻¹
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (h'.congr_fun (fun _ _ => ?_) measurableSet_Ioo)
  field_simp

/-- **Euler's beta integral after the substitution `u = t ^ p`**: for positive `p` and `b`,
`∫ t in 0..1, (1 - t ^ p) ^ (b - 1) = Β(p⁻¹, b) / p`. -/
theorem integral_one_sub_rpow_rpow (hp : 0 < p) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (b - 1) = beta p⁻¹ b / p := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ ht => hasDerivWithinAt_rpow_Ioo ht) (injOn_rpow_Ioo hp)
    (fun u : ℝ => u ^ (p⁻¹ - 1) * (1 - u) ^ (b - 1))
  rw [Real.image_rpow_Ioo_zero_one hp,
    setIntegral_congr_fun measurableSet_Ioo (fun _ ht => abs_deriv_rpow_smul hp b ht),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow_mul_one_sub_rpow (inv_pos.2 hp) hb] at h
  rw [h, mul_div_cancel_left₀ _ hp.ne']

/-- For positive `a`, the symmetric beta kernel `(1 - x²) ^ (a - 1)` is integrable on
`(-1, 1)`. -/
theorem integrableOn_Ioo_one_sub_sq_rpow {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => (1 - x ^ 2) ^ (a - 1)) (Ioo (-1) 1) := by
  let f : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (a - 1)
  have hI : IntervalIntegrable f volume 0 1 := by
    convert intervalIntegrable_one_sub_rpow_rpow (p := (2 : ℝ)) (by norm_num) ha using 1
    ext x
    rw [Real.rpow_two]
  have hIneg : IntervalIntegrable f volume (-1) 0 := by
    have h := (hI.comp_sub_left 0).symm
    simpa only [f, zero_sub, neg_sq, sub_zero] using h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 (hIneg.trans hI)

/-- The symmetric form of Euler's beta integral: for positive `a`, the integral of
`(1 - x²) ^ (a - 1)` over `(-1, 1)` is `Β(1/2, a)`. -/
theorem integral_Ioo_one_sub_sq_rpow {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) ^ (a - 1) = beta (1 / 2) a := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let f : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (a - 1)
  have hIall : IntervalIntegrable f volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 (by
      simpa only [f] using integrableOn_Ioo_one_sub_sq_rpow ha)
  have hI : IntervalIntegrable f volume 0 1 :=
    hIall.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hIneg : IntervalIntegrable f volume (-1) 0 :=
    hIall.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hsym : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f x := by
    simpa only [neg_zero, f, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f).symm
  have hvalue : (∫ x in (0 : ℝ)..1, f x) = beta (1 / 2) a / 2 := by
    convert integral_one_sub_rpow_rpow (p := (2 : ℝ)) (by norm_num) ha using 1
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only [f]
      rw [Real.rpow_two]
    · norm_num
  -- Fold the integrand into `f` so the interval-splitting identities above match syntactically.
  change (∫ x in (-1 : ℝ)..1, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hIneg hI, hsym, hvalue]
  ring

end PowerSubstitution

/-! ### Euler's second beta integral -/

section SecondIntegral

variable {s : ℝ}

/-- Under the chart `u ↦ u / (1 - u)` the integrand of Euler's second beta integral becomes the
integrand of Euler's first one, for every `u < 1`. -/
lemma inv_sq_smul_rpow_mul_one_add_rpow (a b : ℝ) {u : ℝ} (hu : u < 1) :
    ((1 - u) ^ 2)⁻¹ • ((u / (1 - u)) ^ (a - 1) * (1 + u / (1 - u)) ^ (-(a + b))) =
      u ^ (a - 1) * (1 - u) ^ (b - 1) := by
  have h1u : (0 : ℝ) < 1 - u := by linarith
  have hbase := one_add_div_one_sub h1u.ne'
  have e1 : ((1 - u) ^ (2 : ℕ))⁻¹ = (1 - u) ^ (-2 : ℝ) := by
    have hneg : (-2 : ℝ) = -(2 : ℕ) := by norm_num
    rw [hneg, Real.rpow_neg h1u.le, Real.rpow_natCast]
  have e2 : ((1 - u)⁻¹) ^ (-(a + b)) = (1 - u) ^ (a + b) := by
    rw [Real.inv_rpow h1u.le, ← Real.rpow_neg h1u.le, neg_neg]
  have e3 : (1 - u) ^ (-2 : ℝ) * (((1 - u) ^ (a - 1))⁻¹ * (1 - u) ^ (a + b)) =
      (1 - u) ^ (b - 1) := by
    rw [← Real.rpow_neg h1u.le, ← Real.rpow_add h1u, ← Real.rpow_add h1u]
    congr 1
    ring
  rw [smul_eq_mul, hbase, Real.div_rpow_of_pos_right h1u u (a - 1),
    e1, e2, div_eq_mul_inv]
  calc (1 - u) ^ (-2 : ℝ) * (u ^ (a - 1) * ((1 - u) ^ (a - 1))⁻¹ * (1 - u) ^ (a + b))
      = u ^ (a - 1) *
        ((1 - u) ^ (-2 : ℝ) * (((1 - u) ^ (a - 1))⁻¹ * (1 - u) ^ (a + b))) := by ring
    _ = u ^ (a - 1) * (1 - u) ^ (b - 1) := by rw [e3]

/-- The integrand of Euler's second beta integral is integrable on the positive half-line
whenever both parameters are positive. -/
theorem integrableOn_rpow_mul_one_add_rpow (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (Ioi 0) := by
  have hIoo : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
  have hchart := (integrableOn_Ioi_iff_integrableOn_div_one_sub
    (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (ρ := 0) zero_lt_one).2
  simp only [zero_div] at hchart
  apply hchart
  refine hIoo.congr_fun (fun u hu => ?_) measurableSet_Ioo
  exact (inv_sq_smul_rpow_mul_one_add_rpow a b hu.2).symm

private lemma eventually_const_mul_rpow_le_rpow_mul_one_add_rpow (hab : 0 < a + b) :
    ∀ᶠ x in atTop,
      (2 : ℝ) ^ (-(a + b)) * x ^ (-b - 1) ≤
        x ^ (a - 1) * (1 + x) ^ (-(a + b)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hle : 1 + x ≤ 2 * x := by linarith
  have hpos1 : 0 < 1 + x := by linarith
  have hpos2 : 0 < 2 * x := by linarith
  have hpow : (2 * x) ^ (-(a + b)) ≤ (1 + x) ^ (-(a + b)) := by
    rw [Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos1 (a + b))
      (Real.rpow_le_rpow hpos1.le hle hab.le)
  have hmul : (2 * x) ^ (-(a + b)) =
      (2 : ℝ) ^ (-(a + b)) * x ^ (-(a + b)) := by
    rw [Real.mul_rpow (by positivity) hx0.le]
  have hxpow : x ^ (a - 1) * x ^ (-(a + b)) = x ^ (-b - 1) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc
    (2 : ℝ) ^ (-(a + b)) * x ^ (-b - 1) =
        x ^ (a - 1) * ((2 : ℝ) ^ (-(a + b)) * x ^ (-(a + b))) := by
          rw [← hxpow]
          ring
    _ = x ^ (a - 1) * (2 * x) ^ (-(a + b)) := by rw [hmul]
    _ ≤ x ^ (a - 1) * (1 + x) ^ (-(a + b)) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx0.le _)

private lemma not_integrableOn_rpow_mul_one_add_rpow_of_nonpos (hab : 0 < a + b)
    (hb : b ≤ 0) :
    ¬ IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (Ioi 0) := by
  intro h
  let f : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ (-(a + b)) * x ^ (-b - 1)
  have hbound := eventually_const_mul_rpow_le_rpow_mul_one_add_rpow (a := a) (b := b) hab
  have hIoi1 : IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b)))
      (Ioi (1 : ℝ)) := h.mono_set fun x hx ↦ by
    simpa only [mem_Ioi] using lt_trans zero_lt_one hx
  obtain ⟨c, hc⟩ := eventually_atTop.mp hbound
  let d := max c 1
  have hbounded : IntegrableOn f (Ioc (1 : ℝ) d) := by
    refine (ContinuousOn.mul continuousOn_const ?_).integrableOn_compact isCompact_Icc |>.mono_set
      Ioc_subset_Icc_self
    intro x hx
    exact (Real.continuousAt_rpow_const x (-b - 1)
      (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)))).continuousWithinAt
  have htail : IntegrableOn f (Ioi d) := by
    refine (hIoi1.mono_set fun x hx ↦ lt_of_le_of_lt (le_max_right c 1) hx).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one
      (le_trans (le_max_right c 1) (le_of_lt hx))
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hc x (le_trans (le_max_left c 1) (le_of_lt hx))
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hx0.le _)
  have hf : IntegrableOn f (Ioi (1 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right c 1)]
    exact hbounded.union htail
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-b - 1)) (Ioi (1 : ℝ)) := by
    have hunit : IsUnit ((2 : ℝ) ^ (-(a + b))) :=
      isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
    simpa only [f, IntegrableOn, integrable_const_mul_iff hunit] using hf
  rw [integrableOn_Ioi_rpow_iff one_pos] at hpow
  linarith

/-- The integrand of Euler's second beta integral is integrable on the positive half-line exactly
when its tail parameter is positive, provided its exponent at zero is positive. -/
theorem integrableOn_rpow_mul_one_add_rpow_iff (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (Ioi 0) ↔ 0 < b := by
  constructor
  · intro h
    refine lt_of_not_ge fun hb ↦ ?_
    by_cases hab : 0 < a + b
    · exact not_integrableOn_rpow_mul_one_add_rpow_of_nonpos hab hb h
    · have htail : IntegrableOn
          (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (Ioi 1) :=
        h.mono_set fun x hx ↦ by simpa only [mem_Ioi] using lt_trans zero_lt_one hx
      have hpow : IntegrableOn (fun x : ℝ => x ^ (a - 1)) (Ioi 1) := by
        refine htail.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        have hxp : 0 ≤ x ^ (a - 1) := Real.rpow_nonneg hx0.le _
        have hfac : 1 ≤ (1 + x) ^ (-(a + b)) :=
          Real.one_le_rpow (by linarith) (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg hxp]
        exact le_mul_of_one_le_right hxp hfac
      rw [integrableOn_Ioi_rpow_iff one_pos] at hpow
      linarith
  · exact integrableOn_rpow_mul_one_add_rpow ha

/-- **Euler's second beta integral**: for positive parameters the integral of
`x ^ (a - 1) * (1 + x) ^ (-(a + b))` over the positive half-line is `Β(a, b)`. -/
theorem integral_rpow_mul_one_add_rpow (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * (1 + x) ^ (-(a + b)) = beta a b := by
  have hchart := integral_Ioi_eq_integral_div_one_sub
    (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (ρ := 0) zero_lt_one
  simp only [zero_div] at hchart
  rw [hchart, setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_),
    ← integral_rpow_mul_one_sub_rpow ha hb,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  · exact setIntegral_congr_set Ioo_ae_eq_Ioc
  · exact inv_sq_smul_rpow_mul_one_add_rpow a b hu.2

/-! ### The Cauchy-type kernel `(1 + x ^ 2) ^ (-s)` -/

/-- The square root carries the positive half-line onto itself. -/
private lemma image_sqrt_Ioi : Real.sqrt '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact Real.sqrt_pos.mpr ht
  · intro hx
    exact ⟨x ^ 2, mem_Ioi.mpr (pow_pos (mem_Ioi.mp hx) 2), Real.sqrt_sq (mem_Ioi.mp hx).le⟩

/-- The square root is injective on the positive half-line. -/
private lemma injOn_sqrt_Ioi : InjOn Real.sqrt (Ioi 0) := fun _ hu _ hv h =>
  (Real.sqrt_inj (mem_Ioi.1 hu).le (mem_Ioi.1 hv).le).1 h

/-- Under the square root the kernel `(1 + x ^ 2) ^ (-s)` becomes the integrand of Euler's second
beta integral with first parameter `1 / 2`. -/
private lemma abs_deriv_sqrt_smul (s : ℝ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    |1 / (2 * Real.sqrt t)| • ((1 + Real.sqrt t ^ 2) ^ (-s)) =
      2⁻¹ * (t ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-s)) := by
  have ht0 : (0 : ℝ) < t := ht
  have hpow : t ^ (-(1 / 2) : ℝ) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
  rw [smul_eq_mul, Real.sq_sqrt ht0.le, abs_of_nonneg (by positivity), hpow]
  field_simp

/-- The Cauchy-type kernel `(1 + x ^ 2) ^ (-s)` is integrable on the line when `1 / 2 < s`. -/
theorem integrable_one_add_sq_rpow (hs : 1 / 2 < s) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-s)) := by
  have hrs : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
    simp only [Module.finrank_self]
    norm_num at hs ⊢
    linarith
  convert integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hrs using 1
  funext x
  simp only [Real.norm_eq_abs, sq_abs]
  ring_nf

/-- The total mass of the Cauchy-type kernel `(1 + x ^ 2) ^ (-s)` is `Β(1/2, s - 1/2)`. -/
theorem integral_one_add_sq_rpow (hs : 1 / 2 < s) :
    ∫ x : ℝ, (1 + x ^ 2) ^ (-s) = beta (1 / 2) (s - 1 / 2) := by
  have hb := sub_pos.mpr hs
  have hbp := integral_rpow_mul_one_add_rpow (a := 1 / 2) (b := s - 1 / 2) (by norm_num) hb
  have hsum : (1 / 2 : ℝ) + (s - 1 / 2) = s := by ring
  have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  rw [hsum, hsub] at hbp
  have habs : ∫ x : ℝ, (1 + x ^ 2) ^ (-s) = 2 * ∫ x in Ioi (0 : ℝ), (1 + x ^ 2) ^ (-s) := by
    have h := integral_comp_abs (f := fun y : ℝ => (1 + y ^ 2) ^ (-s))
    simp only [sq_abs] at h
    exact h
  rw [habs, ← image_sqrt_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t ht => (Real.hasDerivAt_sqrt (ne_of_gt (mem_Ioi.mp ht))).hasDerivWithinAt)
      injOn_sqrt_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => abs_deriv_sqrt_smul s ht),
    integral_const_mul, hbp]
  ring

/-- The rescaled Cauchy-type kernel is integrable on the line. -/
theorem integrable_one_add_sq_div_rpow {ν s : ℝ} (hν : 0 < ν) (hs : 1 / 2 < s) :
    Integrable fun x : ℝ => (1 + x ^ 2 / ν) ^ (-s) := by
  have hsν : (√ν)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hν).ne'
  have h := (integrable_comp_mul_left_iff
    (fun y : ℝ => (1 + y ^ 2) ^ (-s)) hsν).mpr (integrable_one_add_sq_rpow hs)
  simpa only [Real.inv_sqrt_mul_sq hν.le] using h

/-- **The total mass of a rescaled Cauchy-type kernel.** Rescaling by `√ν` reduces it to
Euler's second beta integral. -/
theorem integral_one_add_sq_div_rpow {ν s : ℝ} (hν : 0 < ν) (hs : 1 / 2 < s) :
    ∫ x : ℝ, (1 + x ^ 2 / ν) ^ (-s) = √ν * beta (1 / 2) (s - 1 / 2) := by
  have h := Measure.integral_comp_inv_mul_left (fun y : ℝ => (1 + y ^ 2) ^ (-s)) √ν
  simp only [Real.inv_sqrt_mul_sq hν.le, abs_of_nonneg (Real.sqrt_nonneg ν), smul_eq_mul] at h
  rw [h, integral_one_add_sq_rpow hs]

/-- The Cauchy-type kernel `(x ^ 2 + b ^ 2) ^ (-s)` is `b ^ (-2 s) (1 + x ^ 2 / b ^ 2) ^ (-s)`. -/
private lemma sq_add_sq_rpow_eq (hb : b ≠ 0) (s x : ℝ) :
    (x ^ 2 + b ^ 2) ^ (-s) = (b ^ 2) ^ (-s) * (1 + x ^ 2 / b ^ 2) ^ (-s) := by
  have hb2 : 0 < b ^ 2 := by positivity
  rw [← Real.mul_rpow hb2.le (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hb2.ne',
    add_comm]

/-- The Cauchy-type kernel `(x ^ 2 + b ^ 2) ^ (-s)` is integrable on the line for `b ≠ 0` and
`1 / 2 < s`. -/
theorem integrable_sq_add_sq_rpow (hb : b ≠ 0) (hs : 1 / 2 < s) :
    Integrable fun x : ℝ => (x ^ 2 + b ^ 2) ^ (-s) := by
  simp_rw [sq_add_sq_rpow_eq hb s]
  exact (integrable_one_add_sq_div_rpow (by positivity) hs).const_mul _

/-- **The total mass of the Cauchy-type kernel `(x ^ 2 + b ^ 2) ^ (-s)`**: for `b ≠ 0` and
`1 / 2 < s`, `∫ (x ^ 2 + b ^ 2) ^ (-s) dx = |b| ^ (1 - 2 s) Β(1/2, s - 1/2)`. -/
theorem integral_sq_add_sq_rpow (hb : b ≠ 0) (hs : 1 / 2 < s) :
    ∫ x : ℝ, (x ^ 2 + b ^ 2) ^ (-s) = |b| ^ (1 - 2 * s) * beta (1 / 2) (s - 1 / 2) := by
  have hab : 0 < |b| := abs_pos.2 hb
  simp_rw [sq_add_sq_rpow_eq hb s]
  rw [integral_const_mul, integral_one_add_sq_div_rpow (by positivity) hs, Real.sqrt_sq_eq_abs,
    ← mul_assoc, ← sq_abs b, ← Real.rpow_natCast |b| 2, ← Real.rpow_mul hab.le,
    ← Real.rpow_add_one hab.ne']
  congr 2
  push_cast
  ring

/-- **Euler's second beta integral in radial form.** For `0 < s < r`, the substitution `u = y ^ 2`
gives `∫ y in Ioi 0, y ^ (s - 1) * (1 + y ^ 2) ^ (-r / 2) = Β(s / 2, (r - s) / 2) / 2`. This is
the radial integral of the Japanese bracket power `(1 + ‖x‖ ^ 2) ^ (-r / 2)`. -/
theorem integral_rpow_mul_one_add_sq_rpow {r : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∫ y in Ioi (0 : ℝ), y ^ (s - 1) * (1 + y ^ 2) ^ (-r / 2) =
      beta (s / 2) ((r - s) / 2) / 2 := by
  have h := integral_comp_rpow_Ioi
    (fun u : ℝ ↦ u ^ (s / 2 - 1) * (1 + u) ^ (-(s / 2 + (r - s) / 2))) two_ne_zero
  rw [integral_rpow_mul_one_add_rpow (by positivity) (by linarith)] at h
  rw [← h, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have hpow : (y ^ (2 : ℝ)) ^ (s / 2 - 1) * y = y ^ (s - 1) := by
    rw [← Real.rpow_mul hy.le, ← Real.rpow_add_one hy.ne']
    congr 1
    ring
  have hexp : -(s / 2 + (r - s) / 2) = -r / 2 := by ring
  rw [← hpow, Real.rpow_two, hexp, abs_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    smul_eq_mul]
  ring

/-- The Mellin transform of a positive linear denominator. -/
theorem integral_rpow_div_add (s a : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + a) =
      a ^ (s - 1) * (Real.pi / Real.sin (Real.pi * s)) := by
  have hbase : ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (1 + x) = Real.pi / Real.sin (Real.pi * s) := by
    have h := integral_rpow_mul_one_add_rpow hs (by linarith : 0 < 1 - s)
    simpa [ProbabilityTheory.beta, Real.Gamma_mul_Gamma_one_sub, Real.rpow_neg_one,
      div_eq_mul_inv] using h
  have h := integral_comp_mul_left_Ioi (fun x : ℝ ↦ x ^ (s - 1) / (x + a)) 0 ha
  rw [mul_zero, smul_eq_mul] at h
  calc
    _ = ∫ x in Ioi (0 : ℝ), a ^ (s - 1) * (x ^ (s - 1) / (1 + x)) := by
      rw [← mul_inv_cancel_left₀ ha.ne' (∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + a)),
        ← h, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [Real.mul_rpow ha.le hx.le]
      field_simp
      ring
    _ = _ := by rw [integral_const_mul, hbase]

/-- Integrability of the Mellin kernel with a positive linear denominator. -/
theorem integrableOn_rpow_div_add (s a : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (x + a)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rpow_div_add s a hs hs1 ha]
  have : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  positivity

/-- The real Stieltjes transform of `x ^ (-s)`: for `0 < s < 1` and `0 < a`,
`∫ x in Ioi 0, x ^ (-s) / (x + a) = π / sin (π s) * a ^ (-s)`. This is
`TauCeti.integral_rpow_div_add` at the exponent `1 - s`. -/
theorem integral_rpow_neg_div_add (s a : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ (-s) / (x + a) =
      Real.pi / Real.sin (Real.pi * s) * a ^ (-s) := by
  have h := integral_rpow_div_add (1 - s) a (by linarith) (by linarith) ha
  rwa [sub_sub_cancel_left, show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring,
    Real.sin_pi_sub, mul_comm] at h

/-- Integrability of `x ↦ x ^ (-s) / (x + a)` on `(0, ∞)`, for `0 < s < 1` and `0 < a`. -/
theorem integrableOn_rpow_neg_div_add (s a : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-s) / (x + a)) (Ioi 0) := by
  simpa only [sub_sub_cancel_left] using
    integrableOn_rpow_div_add (1 - s) a (by linarith) (by linarith) ha

/-- **The Mellin transform of `x / (1 + t x)` in `t`.** For `0 < s < 1` and `x ≥ 0`,
`∫ t in Ioi 0, t ^ (-s) * (x / (1 + t x)) = π / sin (π s) * x ^ s`. For `x > 0` this is
`TauCeti.integral_rpow_neg_div_add` at the point `x⁻¹`, since
`x / (1 + t x) = 1 / (t + x⁻¹)`; unlike that form, the integrand is continuous in `x` up to `x = 0`,
where both sides vanish. -/
theorem integral_rpow_neg_mul_div_one_add_mul (s x : ℝ) (hs : 0 < s) (hs1 : s < 1) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), t ^ (-s) * (x / (1 + t * x)) =
      Real.pi / Real.sin (Real.pi * s) * x ^ s := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow hs.ne']
  calc
    _ = ∫ t in Ioi (0 : ℝ), t ^ (-s) / (t + x⁻¹) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      field_simp
      ring
    _ = _ := by
      rw [integral_rpow_neg_div_add s x⁻¹ hs hs1 (inv_pos.2 hx), Real.inv_rpow hx.le,
        Real.rpow_neg hx.le, inv_inv]

/-- Integrability of `t ↦ t ^ (-s) * (x / (1 + t x))` on `(0, ∞)`, for `0 < s < 1` and
`x ≥ 0`. -/
theorem integrableOn_rpow_neg_mul_div_one_add_mul (s x : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 ≤ x) : IntegrableOn (fun t : ℝ ↦ t ^ (-s) * (x / (1 + t * x))) (Ioi 0) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  refine (integrableOn_rpow_neg_div_add s x⁻¹ hs hs1 (inv_pos.2 hx)).congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  field_simp
  ring

/-- **The Mellin transform of `1 / (1 + y ^ 2)`.** For `0 < s < 2`,
`∫ y in Ioi 0, y ^ (s - 1) / (1 + y ^ 2) = π / (2 * sin (π * s / 2))`. This is the radial
second beta integral at `r = 2`, evaluated by Euler's reflection formula. -/
theorem integral_rpow_div_one_add_sq (hs : 0 < s) (hs2 : s < 2) :
    ∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (1 + y ^ 2) = Real.pi / (2 * Real.sin (Real.pi * s / 2)) := by
  have h := integral_rpow_mul_one_add_sq_rpow (r := 2) hs hs2
  rw [ProbabilityTheory.beta, show s / 2 + (2 - s) / 2 = 1 by ring, Real.Gamma_one, div_one,
    show (2 - s) / 2 = 1 - s / 2 by ring, Real.Gamma_mul_Gamma_one_sub,
    show Real.pi * (s / 2) = Real.pi * s / 2 by ring] at h
  rw [mul_comm 2, ← div_div, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]

/-- **The rescaled Mellin transform of `1 / (1 + y ^ 2)`.** For `0 < s < 2` and every real `t`,
`∫ y in Ioi 0, y ^ (s - 1) / (y ^ 2 + t ^ 2) = |t| ^ (s - 2) * π / (2 * sin (π * s / 2))`.
For `t = 0` both sides vanish: the integrand `y ^ (s - 3)` is not integrable at `0`, and
`0 ^ (s - 2) = 0` because `s ≠ 2`. -/
theorem integral_rpow_div_sq_add_sq (hs : 0 < s) (hs2 : s < 2) (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (y ^ 2 + t ^ 2) =
      |t| ^ (s - 2) * (Real.pi / (2 * Real.sin (Real.pi * s / 2))) := by
  by_cases ht : t = 0
  · subst ht
    rw [abs_zero, Real.zero_rpow (by linarith), zero_mul]
    calc
      _ = ∫ y in Ioi (0 : ℝ), y ^ (s - 3) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        -- Expose subtraction of exponents so `Real.rpow_sub` turns the power into a quotient.
        rw [show s - 3 = (s - 1) - 2 by ring, Real.rpow_sub hy (s - 1) 2, Real.rpow_two]
        simp
      _ = 0 := setIntegral_Ioi_zero_rpow (s - 3)
  have ht' : 0 < |t| := abs_pos.mpr ht
  have h := integral_comp_mul_left_Ioi (fun y : ℝ ↦ y ^ (s - 1) / (y ^ 2 + t ^ 2)) 0 ht'
  rw [mul_zero, smul_eq_mul] at h
  rw [← integral_rpow_div_one_add_sq hs hs2, ← integral_const_mul,
    ← mul_inv_cancel_left₀ ht'.ne' (∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (y ^ 2 + t ^ 2)), ← h,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have e : |t| ^ (s - 2) = |t| ^ (s - 1) / |t| := by
    rw [show s - 2 = (s - 1) - 1 by ring, Real.rpow_sub_one ht'.ne']
  rw [Real.mul_rpow ht'.le hy.le, e, ← sq_abs t, mul_pow]
  field_simp
  ring

/-- For `0 < s < 2` and `t ≠ 0`, the integrand `y ^ (s - 1) / (y ^ 2 + t ^ 2)` is integrable on
the positive half-line. -/
theorem integrableOn_rpow_div_sq_add_sq (hs : 0 < s) (hs2 : s < 2) {t : ℝ} (ht : t ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ y ^ (s - 1) / (y ^ 2 + t ^ 2)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_div_sq_add_sq hs hs2 t]
  have : 0 < Real.sin (Real.pi * s / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  positivity

/-- For `0 < s < 2`,
`∫ y in Ioi 0, y ^ s * (y / (y ^ 2 + t ^ 2) - y⁻¹) = -|t| ^ s * π / (2 * sin (π * s / 2))`. -/
theorem integral_rpow_mul_div_sq_add_sq_sub_inv (hs : 0 < s) (hs2 : s < 2) (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ s * (y / (y ^ 2 + t ^ 2) - y⁻¹) =
      -|t| ^ s * (Real.pi / (2 * Real.sin (Real.pi * s / 2))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [abs_zero, Real.zero_rpow hs.ne', neg_zero, zero_mul,
      setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun y (hy : 0 < y) ↦ by
        simp only
        field_simp
        ring]
    exact integral_zero _ _
  have ht' := abs_pos.mpr ht
  calc
    _ = ∫ y in Ioi (0 : ℝ), (-t ^ 2) * (y ^ (s - 1) / (y ^ 2 + t ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [Real.rpow_sub_one hy.ne']
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, integral_rpow_div_sq_add_sq hs hs2 t, ← sq_abs t,
        Real.rpow_sub ht', Real.rpow_two]
      field_simp

/-- The case `1 < s` of `integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq`: both terms are Mellin
transforms at exponent `s - 1`. -/
private theorem integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq_of_one_lt (hs3 : s < 3)
    (hs1 : 1 < s) {t : ℝ} (ht : t ≠ 0) :
    ∫ y in Ioi (0 : ℝ), y ^ s * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) =
      (t * |t| ^ (s - 1) - t) * (Real.pi / (2 * Real.cos (Real.pi * s / 2))) := by
  have h0 : 0 < s - 1 := by linarith
  have h2 : s - 1 < 2 := by linarith
  have ht' := abs_pos.mpr ht
  have hsin : Real.sin (Real.pi * (s - 1) / 2) = -Real.cos (Real.pi * s / 2) := by
    rw [show Real.pi * (s - 1) / 2 = Real.pi * s / 2 - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two]
  calc
    _ = ∫ y in Ioi (0 : ℝ), (t * (y ^ (s - 1 - 1) / (y ^ 2 + 1 ^ 2)) -
          t ^ 3 * (y ^ (s - 1 - 1) / (y ^ 2 + t ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have hpow : y ^ s = y ^ (s - 1 - 1) * y ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hy]
        congr 1
        push_cast
        ring
      rw [hpow, one_pow, add_comm (y ^ 2) 1]
      field_simp
      ring
    _ = _ := by
      rw [integral_sub ((integrableOn_rpow_div_sq_add_sq h0 h2 one_ne_zero).const_mul t)
        ((integrableOn_rpow_div_sq_add_sq h0 h2 ht).const_mul _),
        integral_const_mul, integral_const_mul, integral_rpow_div_sq_add_sq h0 h2 1,
        integral_rpow_div_sq_add_sq h0 h2 t, abs_one, Real.one_rpow, hsin]
      have key : t ^ 3 * |t| ^ (s - 1 - 2) = t * |t| ^ (s - 1) := by
        rw [show t ^ 3 = t * |t| ^ 2 by rw [sq_abs]; ring, Real.rpow_sub ht' (s - 1),
          Real.rpow_two]
        field_simp
      linear_combination (Real.pi / (2 * Real.cos (Real.pi * s / 2))) * key

/-- For `-1 < s < 3` with `s ≠ 1`,
`∫ y in Ioi 0, y ^ s * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) =
  (t * |t| ^ (s - 1) - t) * π / (2 * cos (π * s / 2))`. -/
theorem integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq (hs : -1 < s) (hs3 : s < 3)
    (hs1 : s ≠ 1) (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ s * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) =
      (t * |t| ^ (s - 1) - t) * (Real.pi / (2 * Real.cos (Real.pi * s / 2))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases hs1.lt_or_gt with hs1 | hs1
  · -- Below one, both terms are Mellin transforms at exponent `s + 1`.
    have h0 : 0 < s + 1 := by linarith
    have h2 : s + 1 < 2 := by linarith
    have hsin : Real.sin (Real.pi * (s + 1) / 2) = Real.cos (Real.pi * s / 2) := by
      rw [show Real.pi * (s + 1) / 2 = Real.pi * s / 2 + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    calc
      _ = ∫ y in Ioi (0 : ℝ), (t * (y ^ (s + 1 - 1) / (y ^ 2 + t ^ 2)) -
            t * (y ^ (s + 1 - 1) / (y ^ 2 + 1 ^ 2))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [add_sub_cancel_right, one_pow, add_comm (y ^ 2) 1]
        ring
      _ = _ := by
        rw [integral_sub ((integrableOn_rpow_div_sq_add_sq h0 h2 ht).const_mul t)
          ((integrableOn_rpow_div_sq_add_sq h0 h2 one_ne_zero).const_mul t),
          integral_const_mul, integral_const_mul, integral_rpow_div_sq_add_sq h0 h2 t,
          integral_rpow_div_sq_add_sq h0 h2 1, abs_one, Real.one_rpow, hsin,
          show s + 1 - 2 = s - 1 by ring]
        ring
  · exact integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq_of_one_lt hs3 hs1 ht

open Topology in
/-- The exponent-one case, which has an elementary logarithmic primitive:
`∫ y in Ioi 0, y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) = -(t * log |t|)`. -/
theorem integral_mul_div_sq_add_sq_sub_div_one_add_sq (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) = -(t * Real.log |t|) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  let F : ℝ → ℝ := fun y ↦ t / 2 * (Real.log (y ^ 2 + t ^ 2) - Real.log (1 + y ^ 2))
  have hpos (y : ℝ) : y ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hpos' (y : ℝ) : 1 + y ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    refine (continuousAt_const.mul (ContinuousAt.sub ?_ ?_)).continuousWithinAt
    · exact (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2 + t ^ 2).continuousAt.log (hpos 0)
    · exact (by fun_prop : Continuous fun y : ℝ ↦ 1 + y ^ 2).continuousAt.log (hpos' 0)
  have hderiv (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) :
      HasDerivAt F (y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2))) y := by
    have h1 := ((hasDerivAt_pow 2 y).add_const (t ^ 2)).log (hpos y)
    have h2 := ((hasDerivAt_pow 2 y).const_add 1).log (hpos' y)
    convert (h1.sub h2).const_mul (t / 2) using 1
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (t / 2 * 0)) := by
    have h1 : Tendsto (fun y : ℝ ↦ 1 + y ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ (1 : ℝ) (tendsto_pow_atTop (α := ℝ) two_ne_zero)
    have h2 : Tendsto (fun y : ℝ ↦ 1 + (t ^ 2 - 1) / (1 + y ^ 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop h1).const_add (1 : ℝ)
    have h3 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).const_mul (t / 2)
    rw [Real.log_one] at h3
    refine h3.congr fun y ↦ ?_
    simp only [Function.comp_apply, F]
    rw [← Real.log_div (hpos y) (hpos' y)]
    congr 2
    field_simp
    ring
  -- The integrand `t (1 - t ^ 2) y / ((y ^ 2 + t ^ 2) (1 + y ^ 2))` has constant sign.
  have hform (y : ℝ) : y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) =
      t * (1 - t ^ 2) * (y / ((y ^ 2 + t ^ 2) * (1 + y ^ 2))) := by
    field_simp [hpos y, hpos' y]
    ring
  have hint : IntegrableOn (fun y ↦ y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2))) (Ioi 0) := by
    rcases le_total 0 (t * (1 - t ^ 2)) with hc | hc
    · refine integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun y (hy : 0 < y) ↦ ?_) hlim
      rw [hform]
      exact mul_nonneg hc (by positivity)
    · refine integrableOn_Ioi_deriv_of_nonpos hcont hderiv (fun y (hy : 0 < y) ↦ ?_) hlim
      rw [hform]
      exact mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp only [F]
  rw [zero_pow two_ne_zero, zero_add, add_zero, Real.log_one, sub_zero, ← sq_abs,
    Real.log_pow]
  push_cast
  ring

open Real in
/-- For `1 < α < 2` and `0 < a`, the Mellin integral
`∫₀^∞ x ^ α ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) dx` is
`-a ^ α π / sin (π α) + a π / (2 cos (π α / 2))`. -/
private theorem integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq_of_one_lt {α a : ℝ}
    (h1 : 1 < α) (hα2 : α < 2) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ α * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) =
      -a ^ α * (π / sin (π * α)) + a * (π / (2 * cos (π * α / 2))) := by
  -- The linear tail cancels, and both remaining terms are Mellin transforms at exponent `α - 1`.
  have h0 : 0 < α - 1 := by linarith
  have h2 : α - 1 < 2 := by linarith
  have hsin : sin (π * (α - 1) / 2) = -cos (π * α / 2) := by
    have he : π * (α - 1) / 2 = π * α / 2 - π / 2 := by ring
    rw [he, sin_sub_pi_div_two]
  have hsin' : sin (π * (α - 1)) = -sin (π * α) := by
    have he : π * (α - 1) = π * α - π := by ring
    rw [he, sin_sub_pi]
  -- Splitting off `y ^ 2` from `y ^ α`, for `y = x` and for `y = a`.
  have hp {y : ℝ} (hy : 0 < y) : y ^ α = y ^ (α - 1 - 1) * y ^ 2 :=
    calc y ^ α = y ^ (α - 1 - 1 + (2 : ℕ)) := by congr 1; push_cast; ring
      _ = _ := rpow_add_natCast hy.ne' _ _
  calc
    _ = ∫ x in Ioi (0 : ℝ), a ^ 2 * (x ^ (α - 1 - 1) / (x + a)) -
        a * (x ^ (α - 1 - 1) / (x ^ 2 + 1 ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [hp hx, one_pow]
      field_simp
      ring
    _ = _ := by
      rw [integral_sub ((integrableOn_rpow_div_add (α - 1) a h0 (by linarith) ha).const_mul _)
        ((integrableOn_rpow_div_sq_add_sq h0 h2 one_ne_zero).const_mul a),
        integral_const_mul, integral_const_mul,
        integral_rpow_div_add (α - 1) a h0 (by linarith) ha,
        integral_rpow_div_sq_add_sq h0 h2 1, abs_one, one_rpow, hsin, hsin', hp ha]
      ring

open Real in
/-- The Mellin integral of the rational sine-compensated Laplace transform, for `a = 0` or for
`0 < α < 2` away from exponent one. The cancellations at zero and infinity permit every
`0 < α < 2`. At `a = 0` both sides are `0` for every `α`. -/
theorem integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq {α a : ℝ}
    (hα : a = 0 ∨ 0 < α ∧ α < 2 ∧ α ≠ 1) (ha : 0 ≤ a) :
    ∫ x in Ioi (0 : ℝ), x ^ α * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) =
      -a ^ α * (π / sin (π * α)) + a * (π / (2 * cos (π * α / 2))) := by
  rcases ha.eq_or_lt with rfl | ha
  · -- The integrand vanishes; at `α = 0` the right side is `0` because `sin 0 = 0`.
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    · simp [zero_rpow hα0]
  obtain ⟨hα, hα2, hα1⟩ := hα.resolve_left ha.ne'
  rcases hα1.lt_or_gt with h1 | h1
  · -- Below one, the two separate Mellin integrals converge.
    have h0 : 0 < α + 1 := by linarith
    have h2 : α + 1 < 2 := by linarith
    have hsin : sin (π * (α + 1) / 2) = cos (π * α / 2) := by
      have he : π * (α + 1) / 2 = π * α / 2 + π / 2 := by ring
      rw [he, sin_add_pi_div_two]
    calc
      _ = ∫ x in Ioi (0 : ℝ), -a * (x ^ (α - 1) / (x + a)) +
          a * (x ^ (α + 1 - 1) / (x ^ 2 + 1 ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        rw [rpow_sub_one hx.ne', add_sub_cancel_right, one_pow]
        field_simp
        ring
      _ = _ := by
        rw [integral_add ((integrableOn_rpow_div_add α a hα h1 ha).const_mul (-a))
          ((integrableOn_rpow_div_sq_add_sq h0 h2 one_ne_zero).const_mul a),
          integral_const_mul, integral_const_mul, integral_rpow_div_add α a hα h1 ha,
          integral_rpow_div_sq_add_sq h0 h2 1, abs_one, one_rpow, hsin,
          rpow_sub_one ha.ne']
        field_simp
  · exact integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq_of_one_lt h1 hα2 ha

open Real Topology in
/-- At exponent one, the rational compensated Laplace integral is logarithmic. -/
theorem integral_mul_inv_add_sub_inv_add_div_one_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) = a * log a := by
  -- This logarithmic primitive has a finite limit at both ends of the half-line.
  let F : ℝ → ℝ := fun x ↦ a / 2 * log (1 + x ^ 2) - a * log (x + a)
  have hpos (x : ℝ) : 1 + x ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    unfold F
    fun_prop (disch := positivity)
  have hderiv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt F (x * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2))) x := by
    have hx : 0 < x := hx
    have h1 := ((hasDerivAt_pow 2 x).const_add 1).log (hpos x)
    have h2 := ((hasDerivAt_id x).add_const a).log (by positivity : x + a ≠ 0)
    convert! (h1.const_mul (a / 2)).sub (h2.const_mul a) using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  -- Bound the rational derivative by an integrable Cauchy kernel.
  have hint : IntegrableOn
      (fun x : ℝ ↦ x * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2))) (Ioi 0) := by
    have hb := (integrableOn_rpow_div_sq_add_sq (s := 1) (by norm_num) (by norm_num)
      one_ne_zero).const_mul ((a + a⁻¹) * a)
    refine hb.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hf : x * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) =
        a / (1 + x ^ 2) * ((a * x - 1) / (x + a)) := by field_simp; ring
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < a / (1 + x ^ 2))]
    have hle : |(a * x - 1) / (x + a)| ≤ a + a⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < x + a), div_le_iff₀ (by positivity)]
      rw [abs_le]
      constructor <;> field_simp <;> nlinarith [sq_nonneg a, mul_nonneg ha.le hx.le]
    calc
      _ ≤ a / (1 + x ^ 2) * (a + a⁻¹) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by simp; ring
  -- Combine the logarithms into a ratio tending to one; their separate limits diverge.
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hratio : Tendsto (fun x : ℝ ↦ (1 + x⁻¹ ^ 2) / (1 + a * x⁻¹) ^ 2)
        atTop (𝓝 1) := by
      simpa only [Pi.div_def, zero_pow two_ne_zero, add_zero, mul_zero, one_pow, div_one]
        using ((tendsto_inv_atTop_zero.pow 2).const_add 1).div
        ((tendsto_inv_atTop_zero.const_mul a).const_add 1 |>.pow 2) (by norm_num)
    have hlog := ((continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (a / 2)
    simp only [log_one, mul_zero] at hlog
    apply hlog.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
    have hxa : x + a ≠ 0 := by positivity
    have hr : (1 + x⁻¹ ^ 2) / (1 + a * x⁻¹) ^ 2 = (1 + x ^ 2) / (x + a) ^ 2 := by
      field_simp
      ring
    simp only [Function.comp_apply]
    rw [hr, log_div (hpos x) (pow_ne_zero 2 hxa), log_pow]
    dsimp [F]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp [F]

end SecondIntegral

/-- For `0 < s < p`, the coefficient `p Β(p - s, s + 1)` is `Γ(s + 1) Γ(p - s) / Γ(p)`. -/
theorem mul_beta_sub_add_one {s p : ℝ} (hs : 0 < s) (hsp : s < p) :
    p * beta (p - s) (s + 1) = Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p := by
  have hp : 0 < p := hs.trans hsp
  have hΓ : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  rw [beta, show p - s + (s + 1) = p + 1 by ring, Real.Gamma_add_one hp.ne']
  field_simp

/-- For `s ≠ 0`, the coefficient `s Β(s, p - s)` is `Γ(s + 1) Γ(p - s) / Γ(p)`. -/
theorem mul_beta_sub {s : ℝ} (p : ℝ) (hs : s ≠ 0) :
    s * beta s (p - s) = Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p := by
  rw [beta, add_sub_cancel, Real.Gamma_add_one hs]
  ring

/-- For `0 < s < p`, the coefficient `Γ(s + 1) Γ(p - s) / Γ(p)` is positive. -/
theorem gamma_add_one_mul_gamma_sub_div_gamma_pos {s p : ℝ} (hs : 0 < s) (hsp : s < p) :
    0 < Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (hs.trans hsp))

end TauCeti

namespace BoundedContinuousFunction

open Filter MeasureTheory Set
open scoped Topology

/-- The unnormalized beta kernel integral `∫ x in (0, 1), x ^ (a - 1) * (1 - x) ^ (b - 1) * f x`
against a bounded continuous function `f` is continuous in the two positive shape parameters
`a` and `b`. -/
theorem continuous_integral_rpow_mul_one_sub_rpow_mul (f : ℝ →ᵇ ℝ) :
    Continuous fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦
      ∫ x in Ioo (0 : ℝ) 1, x ^ ((p.1 : ℝ) - 1) * (1 - x) ^ ((p.2 : ℝ) - 1) * f x := by
  have ha : Continuous fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ (p.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have hb : Continuous fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ (p.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  -- Halving the shapes gives a locally uniform integrable bound at both endpoints.
  let bound : ℝ → ℝ := fun x ↦
    ‖f‖ * (x ^ ((p.1 : ℝ) / 2 - 1) * (1 - x) ^ ((p.2 : ℝ) / 2 - 1))
  have hbound : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2
      ⟨half_pos p.1.property, half_pos p.2.property⟩).const_mul ‖f‖
  apply continuousAt_of_dominated (bound := bound)
  · exact .of_forall fun q ↦
      (((by fun_prop : Measurable fun x : ℝ ↦
        x ^ ((q.1 : ℝ) - 1) * (1 - x) ^ ((q.2 : ℝ) - 1))).mul
        f.continuous.measurable).aestronglyMeasurable
  · have hpa : ∀ᶠ q in 𝓝 p, (p.1 : ℝ) / 2 < (q.1 : ℝ) :=
      ha.continuousAt (lt_mem_nhds (half_lt_self p.1.property))
    have hpb : ∀ᶠ q in 𝓝 p, (p.2 : ℝ) / 2 < (q.2 : ℝ) :=
      hb.continuousAt (lt_mem_nhds (half_lt_self p.2.property))
    filter_upwards [hpa, hpb] with q hqa hqb
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxa := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le
      (sub_le_sub_right hqa.le 1)
    have hxb := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx.2)
      (sub_le_self 1 hx.1.le) (sub_le_sub_right hqb.le 1)
    have hnonneg : 0 ≤ x ^ ((q.1 : ℝ) - 1) * (1 - x) ^ ((q.2 : ℝ) - 1) :=
      mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
    calc
      _ = ‖f x‖ *
          (x ^ ((q.1 : ℝ) - 1) * (1 - x) ^ ((q.2 : ℝ) - 1)) := by
        rw [norm_mul, Real.norm_of_nonneg hnonneg, mul_comm]
      _ ≤ bound x := mul_le_mul (f.norm_coe_le_norm x)
        (mul_le_mul hxa hxb (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
          (Real.rpow_nonneg hx.1.le _)) hnonneg (norm_nonneg _)
  · exact hbound
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ((((Real.continuous_const_rpow hx.1.ne').comp (ha.sub continuous_const)).mul
      ((Real.continuous_const_rpow (sub_pos.mpr hx.2).ne').comp
        (hb.sub continuous_const))).mul continuous_const).continuousAt

end BoundedContinuousFunction

namespace ProbabilityTheory

variable {a b : ℝ}

/-- Euler's beta function is symmetric in its two parameters. -/
theorem beta_comm (a b : ℝ) : beta a b = beta b a := by
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, mul_comm (Real.Gamma a), add_comm a b]

variable (a) in
/-- Legendre's duplication formula expressed through the symmetric beta integral. -/
theorem beta_one_half_left_eq_two_rpow_mul_beta_self :
    beta (1 / 2) a = (2 : ℝ) ^ (2 * a - 1) * beta a a := by
  have hpow : (2 : ℝ) ^ (2 * a - 1) * (2 : ℝ) ^ (1 - 2 * a) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
    exact Real.rpow_zero 2
  have hdup := Real.Gamma_mul_Gamma_add_half a
  have hdup' : √Real.pi * Real.Gamma (2 * a) =
      (2 : ℝ) ^ (2 * a - 1) * (Real.Gamma a * Real.Gamma (a + 1 / 2)) := by
    calc
      _ = ((2 : ℝ) ^ (2 * a - 1) * (2 : ℝ) ^ (1 - 2 * a)) *
          (√Real.pi * Real.Gamma (2 * a)) := by rw [hpow, one_mul]
      _ = _ := by rw [hdup]; ring
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 : (2 : ℝ) ^ (2 * a - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  by_cases hΓa : Real.Gamma a = 0
  · simp [beta, hΓa]
  by_cases hΓh : Real.Gamma (a + 1 / 2) = 0
  · have hΓ₂ : Real.Gamma (2 * a) = 0 := by
      have h := hdup'
      rw [hΓh, mul_zero, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hsqrt
    rw [beta, beta, add_comm (1 / 2) a, ← two_mul a, hΓh, hΓ₂]
    simp
  · have hΓ₂ : Real.Gamma (2 * a) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hdup'
      exact mul_ne_zero h2 (mul_ne_zero hΓa hΓh) hdup'.symm
    rw [beta, beta, Real.Gamma_one_half_eq, add_comm (1 / 2) a, ← two_mul a]
    rw [← mul_div_assoc, div_eq_div_iff hΓh hΓ₂]
    linear_combination Real.Gamma a * hdup'

/-- **A beta product evaluated by Legendre's duplication formula**:
`Β(1/2, s - 1/2) Β(s - 1, s) = π / ((s - 1) 4 ^ (s - 1))` for real `s > 1`, written with
`4 ^ (s - 1) = 2 ^ (2 s - 2)`. -/
theorem beta_one_half_mul_beta_sub_one {s : ℝ} (hs : 1 < s) :
    beta (1 / 2) (s - 1 / 2) * beta (s - 1) s = Real.pi / ((s - 1) * 2 ^ (2 * s - 2)) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (s - 1 / 2)
  rw [show s - 1 / 2 + 1 / 2 = s by ring, show 2 * (s - 1 / 2) = 2 * s - 1 by ring,
    show 1 - (2 * s - 1) = -(2 * s - 2) by ring] at hdup
  have hs1 : 0 < s - 1 := by linarith
  have hΓs : Real.Gamma s = (s - 1) * Real.Gamma (s - 1) := by
    rw [← Real.Gamma_add_one hs1.ne', sub_add_cancel]
  have hΓs1 : 0 < Real.Gamma (s - 1) := Real.Gamma_pos_of_pos hs1
  have hΓ2 : 0 < Real.Gamma (2 * s - 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : (2 : ℝ) ^ (-(2 * s - 2)) * 2 ^ (2 * s - 2) = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  simp only [beta, Real.Gamma_one_half_eq, show 1 / 2 + (s - 1 / 2) = s by ring,
    show s - 1 + s = 2 * s - 1 by ring]
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [hΓs] at hdup
  rw [hΓs, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (√Real.pi * Real.Gamma (s - 1) * (s - 1) * 2 ^ (2 * s - 2)) * hdup +
    (Real.Gamma (2 * s - 1) * Real.Gamma (s - 1) * (s - 1) * 2 ^ (-(2 * s - 2)) *
      2 ^ (2 * s - 2)) * hsq +
    (Real.Gamma (2 * s - 1) * Real.Gamma (s - 1) * (s - 1) * Real.pi) * h2

/-- Euler's beta function at second parameter `1`, for `a` not a negative integer. At `a = 0`
both sides are `0`, through `Γ(0) = 0` and `1 / 0 = 0`; at a negative integer `a` the left side
is `0` (both Gamma values in it are `0`) while `1 / a` is not. See `beta_one_right` for the
simp form under `0 ≤ a`. -/
theorem beta_one_right_of_forall_ne (ha : ∀ n : ℕ, a ≠ -n - 1) : beta a 1 = 1 / a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [ProbabilityTheory.beta]
  have hΓ : Real.Gamma a ≠ 0 := Real.Gamma_ne_zero fun n h => by
    rcases n with _ | n
    · exact ha0 (by simpa using h)
    · exact ha n (by push_cast at h; linarith)
  rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one, Real.Gamma_add_one ha0]
  field_simp

/-- Euler's beta function at first parameter `1`, for `a` not a negative integer. -/
theorem beta_one_left_of_forall_ne (ha : ∀ n : ℕ, a ≠ -n - 1) : beta 1 a = 1 / a := by
  rw [beta_comm, beta_one_right_of_forall_ne ha]

/-- Euler's beta function at second parameter `1`, for `0 ≤ a` (at `a = 0` both sides are `0`).
For the statement off the negative integers, see `beta_one_right_of_forall_ne`. -/
@[simp]
theorem beta_one_right (ha : 0 ≤ a) : beta a 1 = 1 / a :=
  beta_one_right_of_forall_ne fun n h => by linarith [n.cast_nonneg (α := ℝ)]

/-- Euler's beta function at first parameter `1`, for `0 ≤ a` (at `a = 0` both sides are `0`).
For the statement off the negative integers, see `beta_one_left_of_forall_ne`. -/
@[simp]
theorem beta_one_left (ha : 0 ≤ a) : beta 1 a = 1 / a := by
  rw [beta_comm, beta_one_right ha]

/-- The unit step of Euler's beta function in its first parameter. -/
theorem beta_add_one_left (ha : a ≠ 0) (hab : a + b ≠ 0) :
    beta (a + 1) b = a / (a + b) * beta a b := by
  have hshift : a + 1 + b = a + b + 1 := by ring
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, hshift, Real.Gamma_add_one ha,
    Real.Gamma_add_one hab]
  field_simp

/-- The unit step of Euler's beta function in its second parameter. -/
theorem beta_add_one_right (hb : b ≠ 0) (hab : a + b ≠ 0) :
    beta a (b + 1) = b / (a + b) * beta a b := by
  rw [beta_comm, beta_add_one_left hb (by rwa [add_comm]), beta_comm, add_comm b a]

/-- Shifting one unit from the second beta parameter to the first gives a rational ratio. -/
theorem beta_add_one_sub_one_div (ha : 0 < a) (hb : 1 < b) :
    beta (a + 1) (b - 1) / beta a b = a / (b - 1) := by
  have hab : a + (b - 1) ≠ 0 := by linarith
  have hb1 : b - 1 ≠ 0 := by linarith
  have hbase : beta a (b - 1) ≠ 0 := (beta_pos ha (by linarith)).ne'
  have hleft : beta (a + 1) (b - 1) =
      a / (a + (b - 1)) * beta a (b - 1) :=
    beta_add_one_left ha.ne' hab
  have hright : beta a b =
      (b - 1) / (a + (b - 1)) * beta a (b - 1) := by
    simpa using beta_add_one_right (a := a) hb1 hab
  rw [hleft, hright]
  field_simp

/-- Shifting two units from the second beta parameter to the first gives a rational ratio. -/
theorem beta_add_two_sub_two_div (ha : 0 < a) (hb : 2 < b) :
    beta (a + 2) (b - 2) / beta a b =
      a * (a + 1) / ((b - 1) * (b - 2)) := by
  have hstep1 := beta_add_one_sub_one_div ha (by linarith : 1 < b)
  have hstep2 := beta_add_one_sub_one_div (a := a + 1) (b := b - 1)
    (by linarith) (by linarith)
  have hsub : (b - 1) - 1 = b - 2 := by ring
  rw [hsub] at hstep2
  have hbeta : beta (a + 1) (b - 1) ≠ 0 :=
    (beta_pos (by linarith) (by linarith)).ne'
  have hb1 : b - 1 ≠ 0 := by linarith
  have hb2 : b - 2 ≠ 0 := by linarith
  have ha2 : a + 2 = (a + 1) + 1 := by ring
  rw [ha2]
  calc
    beta ((a + 1) + 1) (b - 2) / beta a b =
        (beta ((a + 1) + 1) (b - 2) / beta (a + 1) (b - 1)) *
          (beta (a + 1) (b - 1) / beta a b) := by field_simp
    _ = ((a + 1) / (b - 2)) * (a / (b - 1)) := by rw [hstep1, hstep2]
    _ = a * (a + 1) / ((b - 1) * (b - 2)) := by
      field_simp [hb1, hb2]

/-- Euler's beta function at the symmetric shape parameters `3 / 2`. -/
@[simp]
theorem beta_three_halves_three_halves : beta (3 / 2) (3 / 2) = Real.pi / 8 := by
  have hg := Real.Gamma_nat_add_one_add_half 0
  norm_num at hg
  rw [beta, hg]
  norm_num
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

open Filter Topology in
/-- The values `n B(n, s)` tend to zero for `s > 1`: they equal `Γ(s) Γ(n + 1) / Γ(n + s)`, which
decays like `Γ(s) n ^ (1 - s)`. -/
theorem tendsto_natCast_mul_beta_atTop {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n : ℕ => n * beta n s) atTop (𝓝 0) := by
  have hlim := (Real.tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop hs).const_mul
    (Real.Gamma s)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [beta, Real.Gamma_add_one (Nat.cast_ne_zero.mpr hn)]
  ring

/-- At natural parameters `m > 0` and `n`, the reciprocal of `m * Β(m, n)` is a binomial
coefficient: `(m * Β(m, n))⁻¹ = (n + m - 1).choose m`. At `n = 0` both sides are `0`. -/
theorem natCast_mul_beta_natCast_inv_eq_choose {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((m : ℝ) * beta m n)⁻¹ = ((n + m - 1).choose m : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rcases n with _ | k
  · simp [ProbabilityTheory.beta]
  -- The Gamma arguments are successors of naturals, so `Γ` evaluates to factorials.
  have hsum : ((j + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = ((j + 1 + k : ℕ) : ℝ) + 1 := by
    push_cast; ring
  -- The binomial index `n + m - 1` of the statement, in the form of `Nat.cast_add_choose`.
  have hidx : k + 1 + (j + 1) - 1 = j + 1 + k := by omega
  have hΓ (i : ℕ) : Real.Gamma ((i + 1 : ℕ) : ℝ) = i.factorial := by
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  rw [ProbabilityTheory.beta, hsum, hΓ j, hΓ k, Real.Gamma_nat_eq_factorial, hidx,
    Nat.cast_add_choose, Nat.factorial_succ j]
  push_cast
  field_simp

/-- The reciprocal of the beta function is continuous in the two positive shape parameters. -/
theorem continuous_one_div_beta :
    Continuous fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ (1 / beta p.1 p.2) := by
  have h := (TauCeti.continuous_Gamma_sum_div_prod (ι := Fin 2)).comp
    (continuous_pi (Fin.forall_fin_two.2 ⟨continuous_fst, continuous_snd⟩) :
      Continuous fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ ![p.1, p.2])
  convert h using 1
  ext p
  simp [beta, Fin.sum_univ_two, Fin.prod_univ_two]

end ProbabilityTheory
