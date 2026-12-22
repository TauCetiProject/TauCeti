/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.NoncentralT.Cdf
public import TauCeti.Probability.Distributions.NoncentralT.Transforms

import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observables of random variables with noncentral t laws

This file transfers the cdf, sharp natural-moment thresholds, first and second moments,
variance, exact exponential-integrability domain, and distributional transformations of
noncentral t measures to random variables carrying those laws.

For positive degrees of freedom `ν`, the natural moment of order `n` exists exactly when
`n < ν`, while an exponential moment exists only at parameter zero. Negation reverses the
noncentrality, and squaring gives the corresponding noncentral F law.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  second edition, Wiley, 1995, chapter 31.
-/

public section

noncomputable section

open MeasureTheory Real Set TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega} {X : Omega → ℝ}
  {ν δ : ℝ}

/-! ### Threshold probabilities -/

/-- The threshold probability of a noncentral t random variable is the chi-squared mixture of
the corresponding Gaussian threshold probabilities. -/
theorem measureReal_le_noncentralTMeasure
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 0 < ν) (x : ℝ) :
    P.real {ω | X ω ≤ x} =
      ∫ v, cdf (gaussianReal 0 1) (x * √(v / ν) - δ) ∂chiSquaredMeasure ν := by
  let _ := isProbabilityMeasure_noncentralTMeasure hν δ
  rw [hX.measureReal_le_eq_cdf, cdf_noncentralTMeasure_eq hν]

/-! ### Moments -/

/-- A natural power of a noncentral t random variable is integrable exactly below its degrees
of freedom. -/
theorem integrable_pow_noncentralTMeasure_iff
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 0 < ν) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P ↔ (n : ℝ) < ν := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ n) (by fun_prop)).trans
      (TauCeti.Probability.integrable_pow_noncentralTMeasure_iff hν δ n)

/-- A noncentral t random variable is integrable exactly when its degrees of freedom exceed
one. -/
theorem integrable_noncentralTMeasure_iff
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 0 < ν) :
    Integrable X P ↔ 1 < ν := by
  simpa only [pow_one, Nat.cast_one] using hX.integrable_pow_noncentralTMeasure_iff hν 1

/-- The square of a noncentral t random variable is integrable exactly when its degrees of
freedom exceed two. -/
theorem integrable_sq_noncentralTMeasure_iff
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 0 < ν) :
    Integrable (fun ω ↦ X ω ^ 2) P ↔ 2 < ν := by
  simpa only [Nat.cast_ofNat] using hX.integrable_pow_noncentralTMeasure_iff hν 2

/-- The expectation of a noncentral t random variable on its exact first-moment domain. -/
theorem integral_noncentralTMeasure
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 1 < ν) :
    ∫ ω, X ω ∂P =
      δ * √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_noncentralTMeasure hν]

/-- The second raw moment of a noncentral t random variable on its exact second-moment domain. -/
theorem integral_sq_noncentralTMeasure
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 2 < ν) :
    ∫ ω, X ω ^ 2 ∂P = ν * (1 + δ ^ 2) / (ν - 2) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ 2), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_noncentralTMeasure hν]

/-- The variance of a noncentral t random variable with more than two degrees of freedom. -/
theorem variance_noncentralTMeasure
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 2 < ν) :
    variance X P = ν * (1 + δ ^ 2) / (ν - 2) -
      (δ * √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2)) ^ 2 := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_noncentralTMeasure hν]

/-! ### Exponential integrability -/

/-- The exponential `exp (t * X)` of a noncentral t random variable is integrable exactly at
parameter zero. -/
theorem integrable_exp_mul_noncentralTMeasure_iff
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 0 < ν) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω)) P ↔ t = 0 := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ exp (t * x)) (by fun_prop)).trans
      (TauCeti.Probability.integrable_exp_mul_id_noncentralTMeasure_iff hν δ t)

/-- The exact exponential-integrability domain of a noncentral t random variable is the
singleton containing zero. -/
theorem integrableExpSet_noncentralTMeasure
    (hX : HasLaw X (noncentralTMeasure ν δ) P) (hν : 0 < ν) :
    integrableExpSet X P = {0} := by
  rw [hX.integrableExpSet_eq,
    TauCeti.Probability.integrableExpSet_id_noncentralTMeasure hν]

/-! ### Transformations -/

/-- Negating a variable with a noncentral t law negates its noncentrality. -/
theorem neg_noncentralTMeasure (hX : HasLaw X (noncentralTMeasure ν δ) P) :
    HasLaw (fun ω ↦ -X ω) (noncentralTMeasure ν (-δ)) P :=
  (HasLaw.mk (by fun_prop) (noncentralTMeasure_map_neg ν δ)).fun_comp hX

/-- Squaring a variable with a noncentral t law gives the corresponding noncentral F law. -/
theorem sq_noncentralTMeasure (hX : HasLaw X (noncentralTMeasure ν δ) P) :
    HasLaw (fun ω ↦ X ω ^ 2) (noncentralFMeasure 1 ν (‖δ‖₊ ^ 2)) P :=
  (HasLaw.mk (by fun_prop) (noncentralTMeasure_map_sq ν δ)).fun_comp hX

end ProbabilityTheory.HasLaw
