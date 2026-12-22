/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Skellam.Transforms

import TauCeti.Probability.Distributions.Skellam.Cdf
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observable formulas for the Skellam distribution

This file transfers the cumulative-probability, moment, and transform theory of the Skellam law
to integer-valued random variables carrying that law. Analytic observables use the real cast of
the integer-valued variable. Every natural moment and exponential moment exists; the mean is the
difference of the two Poisson rates and the variance is their sum.

## Main results

* `ProbabilityTheory.HasLaw.measureReal_le_skellamMeasure` gives the cumulative probability as a
  Poisson-weighted series of Poisson cumulative masses;
* `ProbabilityTheory.HasLaw.integrableExpSet_intCast_skellamMeasure`,
  `ProbabilityTheory.HasLaw.mgf_intCast_skellamMeasure`, and
  `ProbabilityTheory.HasLaw.cgf_intCast_skellamMeasure` give the exponential transforms of the
  real cast;
* `ProbabilityTheory.HasLaw.integrable_pow_intCast_skellamMeasure`,
  `ProbabilityTheory.HasLaw.integral_intCast_skellamMeasure`, and
  `ProbabilityTheory.HasLaw.variance_intCast_skellamMeasure` give its natural moments, mean, and
  variance;
* `ProbabilityTheory.HasLaw.charFun_intCast_skellamMeasure` gives the characteristic function of
  the real cast.

## References

* J. G. Skellam, *The frequency distribution of the difference between two Poisson variates
  belonging to different populations*, Journal of the Royal Statistical Society 109 (1946), 296.
-/

public section

noncomputable section

open MeasureTheory Real Set TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory.HasLaw

variable {r₁ r₂ : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℤ}

/-- The cumulative probability of a Skellam random variable is a Poisson-weighted series of
Poisson cumulative masses. -/
theorem measureReal_le_skellamMeasure (hX : HasLaw X (skellamMeasure r₁ r₂) P) (k : ℤ) :
    P.real {ω | X ω ≤ k} =
      ∑' j : ℕ, (exp (-(r₂ : ℝ)) * (r₂ : ℝ) ^ j / j.factorial) *
        if 0 ≤ k + j then
          ∑ i ∈ Finset.range ((k + j).toNat + 1),
            exp (-(r₁ : ℝ)) * (r₁ : ℝ) ^ i / i.factorial
        else 0 := by
  rw [hX.measureReal_eq (p := fun n : ℤ ↦ n ≤ k) measurableSet_Iic, Iic_def,
    TauCeti.Probability.skellamMeasure_real_Iic]

/-- Every real exponential of the real cast of a Skellam random variable is integrable. -/
theorem integrable_exp_mul_intCast_skellamMeasure
    (hX : HasLaw X (skellamMeasure r₁ r₂) P) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * (X ω : ℝ))) P := by
  simpa only [Function.comp_def] using
    hX.integrable_comp (TauCeti.Probability.integrable_exp_mul_intCast_skellamMeasure r₁ r₂ t)

/-- The exact exponential-integrability domain of the real cast of a Skellam random variable is
the whole real line. -/
theorem integrableExpSet_intCast_skellamMeasure
    (hX : HasLaw X (skellamMeasure r₁ r₂) P) :
    integrableExpSet (fun ω ↦ (X ω : ℝ)) P = Set.univ := by
  simpa only [Function.comp_def] using
    (hX.integrableExpSet_comp (f := (Int.cast : ℤ → ℝ)) (by fun_prop)).trans
      (TauCeti.Probability.integrableExpSet_intCast_skellamMeasure r₁ r₂)

/-- Every natural moment of the real cast of a Skellam random variable is integrable. -/
theorem integrable_pow_intCast_skellamMeasure
    (hX : HasLaw X (skellamMeasure r₁ r₂) P) (n : ℕ) :
    Integrable (fun ω ↦ (X ω : ℝ) ^ n) P := by
  simpa only [Function.comp_def] using
    hX.integrable_comp (TauCeti.Probability.integrable_pow_intCast_skellamMeasure r₁ r₂ n)

/-- The mean of the real cast of a Skellam random variable is the difference of its rates. -/
theorem integral_intCast_skellamMeasure (hX : HasLaw X (skellamMeasure r₁ r₂) P) :
    ∫ ω, (X ω : ℝ) ∂P = (r₁ : ℝ) - r₂ := by
  rw [← Function.comp_def (f := (Int.cast : ℤ → ℝ)), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_intCast_skellamMeasure]

/-- The variance of the real cast of a Skellam random variable is the sum of its rates. -/
theorem variance_intCast_skellamMeasure (hX : HasLaw X (skellamMeasure r₁ r₂) P) :
    variance (fun ω ↦ (X ω : ℝ)) P = (r₁ : ℝ) + r₂ := by
  rw [← covariance_self (by fun_prop)]
  rw [hX.covariance_fun_comp (f := (Int.cast : ℤ → ℝ))
    (g := (Int.cast : ℤ → ℝ)) (by fun_prop) (by fun_prop)]
  rw [covariance_self (by fun_prop), TauCeti.Probability.variance_intCast_skellamMeasure]

/-- The moment-generating function of the real cast of a Skellam random variable. -/
theorem mgf_intCast_skellamMeasure (hX : HasLaw X (skellamMeasure r₁ r₂) P) (t : ℝ) :
    mgf (fun ω ↦ (X ω : ℝ)) P t =
      exp ((r₁ : ℝ) * (exp t - 1) + (r₂ : ℝ) * (exp (-t) - 1)) := by
  rw [mgf, ← Function.comp_def (f := fun k : ℤ ↦ exp (t * (k : ℝ))),
    hX.integral_comp (by fun_prop), ← mgf,
    TauCeti.Probability.mgf_intCast_skellamMeasure]

/-- The cumulant-generating function of the real cast of a Skellam random variable. -/
theorem cgf_intCast_skellamMeasure (hX : HasLaw X (skellamMeasure r₁ r₂) P) (t : ℝ) :
    cgf (fun ω ↦ (X ω : ℝ)) P t =
      (r₁ : ℝ) * (exp t - 1) + (r₂ : ℝ) * (exp (-t) - 1) := by
  rw [cgf, hX.mgf_intCast_skellamMeasure, log_exp]

/-- The characteristic function of the real cast of a Skellam random variable. -/
theorem charFun_intCast_skellamMeasure (hX : HasLaw X (skellamMeasure r₁ r₂) P) (t : ℝ) :
    charFun (P.map fun ω ↦ (X ω : ℝ)) t =
      Complex.exp ((r₁ : ℂ) * (Complex.exp (t * Complex.I) - 1) +
        (r₂ : ℂ) * (Complex.exp (-t * Complex.I) - 1)) := by
  have hcast : HasLaw (fun ω ↦ (X ω : ℝ))
      ((skellamMeasure r₁ r₂).map (Int.cast : ℤ → ℝ)) P := by
    simpa only [Function.comp_def] using
      (hasLaw_map (P := skellamMeasure r₁ r₂) (by fun_prop :
        AEMeasurable (Int.cast : ℤ → ℝ) (skellamMeasure r₁ r₂))).comp hX
  rw [hcast.map_eq, TauCeti.Probability.charFun_map_intCast_skellamMeasure]

end ProbabilityTheory.HasLaw
