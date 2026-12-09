/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PowerBias
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Power-biased beta laws

The beta family is closed under power biasing (`MeasureTheory.Measure.powerBias`): multiplying the
density by `x ^ q` only shifts the first shape parameter, by `q`, and changes the normalizing
constant. More generally, weighting the beta law by `x ^ q * (1 - x) ^ r`, without normalizing,
shifts both shape parameters and scales the law by a quotient of beta functions.

* `TauCeti.Probability.withDensity_rpow_mul_one_sub_rpow_betaMeasure` — without normalizing,
  weighting `Beta(a, b)` by `x ^ q * (1 - x) ^ r` gives `B(a + q, b + r) / B(a, b)` times
  `Beta(a + q, b + r)` whenever `0 < a + q` and `0 < b + r`. With `q = k` and `r = n - k` for
  natural `k ≤ n` this is a beta prior times a binomial likelihood, up to the factor `C(n, k)`.
* `TauCeti.Probability.powerBias_betaMeasure` — `Beta(a, b)^⟨q⟩ = Beta(a + q, b)` for `q > -a`.
* `TauCeti.Probability.powerBias_betaMeasure_of_le` — for `q ≤ -a` the power bias is zero.
* `TauCeti.Probability.isProbabilityMeasure_powerBias_betaMeasure_iff` — the power bias is a
  probability measure exactly when `q > -a`.

The two-sided identity is proved pointwise on the densities, using
`TauCeti.Probability.betaPDFReal_mul_rpow_mul_one_sub_rpow`. The power-biasing identity is its
case `r = 0`: the power bias normalizes the weighted law, whose total mass is the scalar
`B(a + q, b) / B(a, b)`. The range of `q` is exactly the range on which `x ^ q` is integrable, so
on it the power-biased law is a probability measure.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  2nd ed., Wiley, 1995, ch. 25.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

/-- Weighting the beta law of shapes `a` and `b` by `x ^ q * (1 - x) ^ r`, whenever `0 < a + q`
and `0 < b + r`, gives the beta law of shapes `a + q` and `b + r`, scaled by the quotient
`B(a + q, b + r) / B(a, b)` of beta functions. -/
theorem withDensity_rpow_mul_one_sub_rpow_betaMeasure {a b q r : ℝ} (hq : 0 < a + q)
    (hr : 0 < b + r) :
    ((betaMeasure a b).withDensity fun x ↦ ENNReal.ofReal (x ^ q * (1 - x) ^ r)) =
      ENNReal.ofReal (beta (a + q) (b + r) / beta a b) • betaMeasure (a + q) (b + r) := by
  rw [betaMeasure_eq_withDensity_ofReal, betaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (measurable_betaPDFReal a b).ennreal_ofReal (by fun_prop),
    ← withDensity_smul _ (measurable_betaPDFReal _ _).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : 0 < x ∧ x < 1
  · rw [← ENNReal.ofReal_mul' (mul_nonneg (rpow_nonneg hx.1.le q)
        (rpow_nonneg (sub_pos.2 hx.2).le r)),
      ← ENNReal.ofReal_mul' (betaPDFReal_nonneg hq hr x)]
    congr 1
    have hB := (beta_pos hq hr).ne'
    rw [betaPDFReal_mul_rpow_mul_one_sub_rpow hx, betaPDFReal, ite_eq_left hx]
    field_simp
  · simp [betaPDFReal, hx]

/-- Biasing the beta law of shapes `a` and `b` by `x ^ q` shifts the first shape to `a + q`. -/
theorem powerBias_betaMeasure {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : -a < q) :
    (betaMeasure a b).powerBias q = betaMeasure (a + q) b := by
  have haq : 0 < a + q := by linarith
  have := isProbabilityMeasureBeta haq hb
  -- The `r = 0` case of the two-sided reweighting; its total mass is the scalar.
  have h := withDensity_rpow_mul_one_sub_rpow_betaMeasure (r := 0) haq (by simpa using hb)
  simp only [rpow_zero, mul_one, add_zero] at h
  have hc : ENNReal.ofReal (beta (a + q) b / beta a b) ≠ 0 := by
    simpa using div_pos (beta_pos haq hb) (beta_pos ha hb)
  rw [Measure.powerBias_eq_smul_withDensity, ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, h, smul_apply, measure_univ, smul_eq_mul,
    mul_one, smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul]

/-- At or below the sharp threshold `q ≤ -a` the power `x ^ q` is not integrable under the beta
law, so the totalized power bias is the zero measure. -/
theorem powerBias_betaMeasure_of_le {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : q ≤ -a) :
    (betaMeasure a b).powerBias q = 0 := by
  refine Measure.powerBias_eq_zero_of_not_integrable
    ((ae_mem_Ioo_betaMeasure a b).mono fun _ hx => hx.1.le) fun h => ?_
  have := (integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (q := q) (s := 0) ha hb).1
    (by simpa using h)
  linarith [this.1]

/-- A power-biased beta law is a probability measure exactly above the sharp threshold `-a`. -/
theorem isProbabilityMeasure_powerBias_betaMeasure_iff {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure ((betaMeasure a b).powerBias q) ↔ -a < q := by
  refine ⟨fun hprob => not_le.1 fun hq => ?_, fun hq => ?_⟩
  · simpa [powerBias_betaMeasure_of_le ha hb hq] using hprob.measure_univ
  · rw [powerBias_betaMeasure ha hb hq]
    exact isProbabilityMeasureBeta (by linarith) hb

end TauCeti.Probability
