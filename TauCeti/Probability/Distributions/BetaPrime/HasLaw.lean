/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaPrime.Moments

import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Random variables with a beta-prime law

This file transfers the elementary measure-level theory of the beta-prime distribution to real
random variables carrying that law. It records almost-sure positivity, threshold probabilities,
the sharp real- and natural-power moment criteria and formulas, the mean and variance, and the
exact exponential-integrability domain.

The formulas follow N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate
Distributions*, vol. 2, 2nd ed., Wiley (1995), ch. 25.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {a b q : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with a beta-prime law is almost surely positive. This includes invalid
parameters, where the totalized law is the zero measure. -/
theorem ae_mem_Ioi_betaPrimeMeasure (hX : HasLaw X (betaPrimeMeasure a b) P) :
    ∀ᵐ ω ∂P, X ω ∈ Ioi 0 :=
  hX.ae (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b)

/-- The threshold probability of a beta-prime random variable is zero at nonpositive thresholds
and otherwise is the regularized incomplete Beta function at `x / (1 + x)`. -/
theorem measureReal_le_betaPrimeMeasure (hX : HasLaw X (betaPrimeMeasure a b) P)
    (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    P.real {ω | X ω ≤ x} =
      if x ≤ 0 then 0 else TauCeti.regularizedIncompleteBeta a b (x / (1 + x)) := by
  let _ := isProbabilityMeasure_betaPrimeMeasure ha hb
  rw [hX.measureReal_le_eq_cdf, TauCeti.Probability.cdf_betaPrimeMeasure_eq ha hb]

/-! ### Moments -/

/-- A real power of a beta-prime random variable is integrable exactly between the two shape
thresholds. -/
theorem integrable_rpow_betaPrimeMeasure_iff
    (hX : HasLaw X (betaPrimeMeasure a b) P) (ha : 0 < a) (hb : 0 < b) (q : ℝ) :
    Integrable (fun ω ↦ X ω ^ q) P ↔ -a < q ∧ q < b := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ q) (by fun_prop)).trans
      (TauCeti.Probability.integrable_rpow_betaPrimeMeasure_iff ha hb q)

/-- The real-power moments of a beta-prime random variable. -/
theorem integral_rpow_betaPrimeMeasure
    (hX : HasLaw X (betaPrimeMeasure a b) P) (ha : 0 < a) (hb : 0 < b)
    (hqa : -a < q) (hqb : q < b) :
    ∫ ω, X ω ^ q ∂P = beta (a + q) (b - q) / beta a b := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_betaPrimeMeasure ha hb hqa hqb]

/-- A natural power of a beta-prime random variable is integrable exactly when its order is less
than the second shape parameter. -/
theorem integrable_pow_betaPrimeMeasure_iff
    (hX : HasLaw X (betaPrimeMeasure a b) P) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P ↔ (n : ℝ) < b := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ n) (by fun_prop)).trans
      (TauCeti.Probability.integrable_pow_betaPrimeMeasure_iff ha hb n)

/-- The natural moments of a beta-prime random variable, including order zero. -/
theorem integral_pow_betaPrimeMeasure
    (hX : HasLaw X (betaPrimeMeasure a b) P) (ha : 0 < a) (n : ℕ)
    (hn : (n : ℝ) < b) :
    ∫ ω, X ω ^ n ∂P = beta (a + n) (b - n) / beta a b := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_betaPrimeMeasure ha n hn]

/-- A beta-prime random variable is integrable exactly when its second shape parameter exceeds
one. -/
theorem integrable_betaPrimeMeasure_iff
    (hX : HasLaw X (betaPrimeMeasure a b) P) (ha : 0 < a) (hb : 0 < b) :
    Integrable X P ↔ 1 < b :=
  (hX.integrable_comp_iff aestronglyMeasurable_id).trans
    (TauCeti.Probability.integrable_id_betaPrimeMeasure_iff ha hb)

/-- The expectation of a beta-prime random variable with finite first moment is
`a / (b - 1)`. -/
theorem integral_betaPrimeMeasure (hX : HasLaw X (betaPrimeMeasure a b) P)
    (ha : 0 < a) (hb : 1 < b) :
    ∫ ω, X ω ∂P = a / (b - 1) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_betaPrimeMeasure ha hb]

/-- The variance of a beta-prime random variable with finite second moment is
`a * (a + b - 1) / ((b - 2) * (b - 1) ^ 2)`. -/
theorem variance_betaPrimeMeasure (hX : HasLaw X (betaPrimeMeasure a b) P)
    (ha : 0 < a) (hb : 2 < b) :
    variance X P = a * (a + b - 1) / ((b - 2) * (b - 1) ^ 2) := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_betaPrimeMeasure ha hb]

/-! ### Exponential integrability -/

/-- The exponential `exp (t * X)` of a beta-prime random variable is integrable exactly when
`t ≤ 0`. -/
theorem integrable_exp_mul_betaPrimeMeasure_iff
    (hX : HasLaw X (betaPrimeMeasure a b) P) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ t ≤ 0 := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)).trans
      (TauCeti.Probability.integrable_exp_mul_id_betaPrimeMeasure_iff ha hb t)

/-- The exact exponential-integrability domain of a beta-prime random variable is the
nonpositive half-line. -/
theorem integrableExpSet_betaPrimeMeasure
    (hX : HasLaw X (betaPrimeMeasure a b) P) (ha : 0 < a) (hb : 0 < b) :
    integrableExpSet X P = Iic 0 := by
  rw [hX.integrableExpSet_eq,
    TauCeti.Probability.integrableExpSet_id_betaPrimeMeasure ha hb]

end ProbabilityTheory.HasLaw
