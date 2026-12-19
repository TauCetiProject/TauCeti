/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.LogLogistic.Moments

import TauCeti.Probability.Cdf
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observable formulas for log-logistic random variables

This file transfers the theory of the log-logistic law with scale `a > 0` and shape `b > 0` to
real random variables carrying that law: almost-sure positivity, the threshold probability
`P(X ≤ x) = (1 + (x / a) ^ (-b))⁻¹` for `0 < x`, the survival probability
`P(x < X) = (1 + (x / a) ^ b)⁻¹` for `0 ≤ x`, the sharp real-power moment criterion `|q| < b`
with the moments `E[X ^ q] = a ^ q * Γ(1 + q / b) * Γ(1 - q / b)`, the mean for `b > 1`, the
variance for `b > 2`, and the exact exponential-integrability domain `Set.Iic 0`.

## Main results

* `ProbabilityTheory.HasLaw.measureReal_le_logLogisticMeasure` and
  `ProbabilityTheory.HasLaw.measureReal_lt_logLogisticMeasure` give the threshold and survival
  probabilities;
* `ProbabilityTheory.HasLaw.integrable_rpow_logLogisticMeasure_iff` and
  `ProbabilityTheory.HasLaw.integral_rpow_logLogisticMeasure` give the real-power moments on their
  sharp domain, with natural-power forms;
* `ProbabilityTheory.HasLaw.integrable_logLogisticMeasure_iff`,
  `ProbabilityTheory.HasLaw.integral_logLogisticMeasure` and
  `ProbabilityTheory.HasLaw.variance_logLogisticMeasure` give the mean and variance;
* `ProbabilityTheory.HasLaw.integrable_exp_mul_logLogisticMeasure_iff` and
  `ProbabilityTheory.HasLaw.integrableExpSet_logLogisticMeasure` give the exact
  exponential-integrability domain.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd ed.,
  Wiley (1995), ch. 23.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {a b q : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with a log-logistic law is almost surely positive. This includes invalid
parameters, where the totalized law is the zero measure. -/
theorem ae_mem_Ioi_logLogisticMeasure (hX : HasLaw X (logLogisticMeasure a b) P) :
    ∀ᵐ ω ∂P, X ω ∈ Ioi 0 :=
  hX.ae (TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure a b)

/-! ### Threshold and survival probabilities -/

/-- The threshold probability of a log-logistic random variable: `P(X ≤ x)` is `0` for `x ≤ 0`
and `(1 + (x / a) ^ (-b))⁻¹` for `0 < x`. -/
theorem measureReal_le_logLogisticMeasure (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    P.real {ω | X ω ≤ x} = if x ≤ 0 then 0 else (1 + (x / a) ^ (-b))⁻¹ := by
  have := isProbabilityMeasure_logLogisticMeasure ha hb
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, Iic_def, ← cdf_eq_real,
    cdf_logLogisticMeasure_eq ha hb]

/-- The survival probability of a log-logistic random variable: `P(x < X) = (1 + (x / a) ^ b)⁻¹`
for `0 ≤ x`. At `x = a` it is `1 / 2`, so the scale is the median. -/
theorem measureReal_lt_logLogisticMeasure (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < X ω} = (1 + (x / a) ^ b)⁻¹ := by
  have := isProbabilityMeasure_logLogisticMeasure ha hb
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ x < y) measurableSet_Ioi, Ioi_def,
    Measure.measureReal_Ioi_eq_one_sub_cdf, one_sub_cdf_logLogisticMeasure ha hb hx]

/-! ### Moments -/

/-- **The sharp real-power moment criterion for random variables.** A real power `X ^ q` of a
log-logistic random variable is integrable exactly when `|q| < b`. -/
theorem integrable_rpow_logLogisticMeasure_iff (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 0 < b) (q : ℝ) :
    Integrable (fun ω ↦ X ω ^ q) P ↔ |q| < b := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ q) (by fun_prop)).trans
      (TauCeti.Probability.integrable_rpow_logLogisticMeasure_iff ha hb q)

/-- The real-power moments of a log-logistic random variable: for `|q| < b`,
`E[X ^ q] = a ^ q * Γ(1 + q / b) * Γ(1 - q / b)`. -/
theorem integral_rpow_logLogisticMeasure (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hq : |q| < b) :
    ∫ ω, X ω ^ q ∂P = a ^ q * Real.Gamma (1 + q / b) * Real.Gamma (1 - q / b) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_logLogisticMeasure ha hq]

/-- A natural power `X ^ n` of a log-logistic random variable is integrable exactly when
`n < b`. -/
theorem integrable_pow_logLogisticMeasure_iff (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P ↔ (n : ℝ) < b := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ n) (by fun_prop)).trans
      (TauCeti.Probability.integrable_pow_logLogisticMeasure_iff ha hb n)

/-- The natural moments of a log-logistic random variable: for `n < b`,
`E[X ^ n] = a ^ n * Γ(1 + n / b) * Γ(1 - n / b)`. -/
theorem integral_pow_logLogisticMeasure (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) {n : ℕ} (hn : (n : ℝ) < b) :
    ∫ ω, X ω ^ n ∂P = a ^ n * Real.Gamma (1 + n / b) * Real.Gamma (1 - n / b) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_logLogisticMeasure ha hn]

/-- A log-logistic random variable is integrable exactly when its shape exceeds one. -/
theorem integrable_logLogisticMeasure_iff (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 0 < b) :
    Integrable X P ↔ 1 < b :=
  (hX.integrable_comp_iff aestronglyMeasurable_id).trans
    (TauCeti.Probability.integrable_id_logLogisticMeasure_iff ha hb)

/-- The expectation of a log-logistic random variable of shape `b > 1` is
`a * Γ(1 + 1 / b) * Γ(1 - 1 / b)`. -/
theorem integral_logLogisticMeasure (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 1 < b) :
    ∫ ω, X ω ∂P = a * Real.Gamma (1 + 1 / b) * Real.Gamma (1 - 1 / b) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_logLogisticMeasure ha hb]

/-- The variance of a log-logistic random variable of shape `b > 2` is
`a ^ 2 * (Γ(1 + 2 / b) * Γ(1 - 2 / b) - (Γ(1 + 1 / b) * Γ(1 - 1 / b)) ^ 2)`. -/
theorem variance_logLogisticMeasure (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 2 < b) :
    variance X P =
      a ^ 2 * (Real.Gamma (1 + 2 / b) * Real.Gamma (1 - 2 / b) -
        (Real.Gamma (1 + 1 / b) * Real.Gamma (1 - 1 / b)) ^ 2) := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_logLogisticMeasure ha hb]

/-! ### Exponential integrability -/

/-- The exponential `exp (t * X)` of a log-logistic random variable is integrable exactly when
`t ≤ 0`. -/
theorem integrable_exp_mul_logLogisticMeasure_iff (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ t ≤ 0 := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)).trans
      (TauCeti.Probability.integrable_exp_mul_id_logLogisticMeasure_iff ha hb t)

/-- The exact exponential-integrability domain of a log-logistic random variable is
`Set.Iic 0`. -/
theorem integrableExpSet_logLogisticMeasure (hX : HasLaw X (logLogisticMeasure a b) P)
    (ha : 0 < a) (hb : 0 < b) :
    integrableExpSet X P = Iic 0 := by
  rw [hX.integrableExpSet_eq, TauCeti.Probability.integrableExpSet_id_logLogisticMeasure ha hb]

end ProbabilityTheory.HasLaw
