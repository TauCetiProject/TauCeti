/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.GeneralizedNormal.Cdf
public import TauCeti.Probability.Distributions.GeneralizedNormal.Moments
public import TauCeti.Probability.Distributions.GeneralizedNormal.Transforms

import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observable formulas for generalized normal random variables

This file transfers the cdf, moment, and exponential-integrability theory of the generalized
normal law to real random variables carrying that law. For positive scale `s` and shape `p`, it
gives the threshold probability, the sharp absolute central-moment criterion and formula, all
natural central moments, the mean and variance, and the exact exponential-integrability domain.

The formulas follow S. Nadarajah, *A generalized normal distribution*, Journal of Applied
Statistics 32(7), 685–694 (2005).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {m s p q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-! ### Threshold probabilities -/

/-- The threshold probability of a generalized normal random variable, expressed through the
regularized lower incomplete Gamma function. -/
theorem measureReal_le_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p) (x : ℝ) :
    P.real {ω | X ω ≤ x} =
      (1 + Real.sign (x - m) * TauCeti.regularizedGamma p⁻¹ (|(x - m) / s| ^ p)) / 2 := by
  let _ := isProbabilityMeasure_generalizedNormalMeasure hs hp m
  rw [hX.measureReal_le_eq_cdf, cdf_generalizedNormalMeasure_eq hs hp]

/-! ### Moments -/

/-- A random variable with a generalized normal law has every natural raw moment. -/
theorem integrable_pow_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P :=
  hX.integrable_fun_comp
    (TauCeti.Probability.integrable_pow_generalizedNormalMeasure m s p n)

/-- The raw moments of a random variable with a generalized normal law. -/
theorem integral_pow_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p) (n : ℕ) :
    ∫ ω, X ω ^ n ∂P =
      ∑ k ∈ Finset.range (n / 2 + 1), (n.choose (2 * k) : ℝ) * m ^ (n - 2 * k) *
        s ^ (2 * k) * Real.Gamma (((2 * k : ℕ) + 1) / p) / Real.Gamma p⁻¹ := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_generalizedNormalMeasure hs hp]

/-- A real absolute central moment of a generalized normal random variable is integrable exactly
when its exponent is greater than `-1`. -/
theorem integrable_rpow_abs_sub_generalizedNormalMeasure_iff
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p) (q : ℝ) :
    Integrable (fun ω ↦ |X ω - m| ^ q) P ↔ -1 < q := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x - m| ^ q)
      (generalizedNormalMeasure m s p) :=
    ((by fun_prop : Measurable fun x : ℝ ↦ |x - m|).pow_const q).aestronglyMeasurable
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ |x - m| ^ q) hmeas).trans
      (TauCeti.Probability.integrable_rpow_abs_sub_generalizedNormalMeasure_iff hs hp m)

/-- The real absolute central moments of a generalized normal random variable. -/
theorem integral_rpow_abs_sub_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p)
    (hq : -1 < q) :
    ∫ ω, |X ω - m| ^ q ∂P =
      s ^ q * Real.Gamma ((q + 1) / p) / Real.Gamma p⁻¹ := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x - m| ^ q)
      (generalizedNormalMeasure m s p) :=
    ((by fun_prop : Measurable fun x : ℝ ↦ |x - m|).pow_const q).aestronglyMeasurable
  rw [← Function.comp_def (f := fun x : ℝ ↦ |x - m| ^ q),
    hX.integral_comp hmeas,
    TauCeti.Probability.integral_rpow_abs_sub_generalizedNormalMeasure hs hp hq]

/-- Every natural central moment of a generalized normal random variable is integrable, including
for invalid parameters where the totalized law is zero. -/
theorem integrable_pow_sub_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (n : ℕ) :
    Integrable (fun ω ↦ (X ω - m) ^ n) P :=
  hX.integrable_fun_comp
    (TauCeti.Probability.integrable_pow_sub_generalizedNormalMeasure m s p n)

/-- Every odd central moment of a generalized normal random variable vanishes. -/
theorem integral_pow_sub_generalizedNormalMeasure_of_odd
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) {n : ℕ} (hn : Odd n) :
    ∫ ω, (X ω - m) ^ n ∂P = 0 := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ (x - m) ^ n),
    hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_sub_generalizedNormalMeasure_of_odd hn]

/-- The even central moments of a generalized normal random variable. -/
theorem integral_pow_sub_generalizedNormalMeasure_of_even
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p)
    {n : ℕ} (hn : Even n) :
    ∫ ω, (X ω - m) ^ n ∂P =
      s ^ n * Real.Gamma (((n : ℝ) + 1) / p) / Real.Gamma p⁻¹ := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ (x - m) ^ n),
    hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_sub_generalizedNormalMeasure_of_even hs hp hn]

/-- A generalized normal random variable is integrable at every parameter, including when its
totalized law is zero. -/
theorem integrable_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) : Integrable X P :=
  hX.integrable_fun_comp (TauCeti.Probability.integrable_id_generalizedNormalMeasure m s p)

/-- The expectation of a generalized normal random variable is its location. -/
theorem integral_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p) :
    ∫ ω, X ω ∂P = m := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_generalizedNormalMeasure hs hp]

/-- The variance of a generalized normal random variable. -/
theorem variance_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p) :
    variance X P = s ^ 2 * Real.Gamma (3 / p) / Real.Gamma p⁻¹ := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_generalizedNormalMeasure hs hp]

/-! ### Exponential integrability -/

/-- The exact exponential-integrability domain of a generalized normal random variable. It is all
of `ℝ` above shape one, the open interval `(-s⁻¹, s⁻¹)` at shape one, and `{0}` below shape
one. -/
theorem integrableExpSet_generalizedNormalMeasure
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p) :
    integrableExpSet X P =
      if 1 < p then univ else if p = 1 then Ioo (-s⁻¹) s⁻¹ else {0} := by
  rw [hX.integrableExpSet_eq,
    TauCeti.Probability.integrableExpSet_id_generalizedNormalMeasure hs hp]

/-- An exponential moment of a generalized normal random variable is finite at every rate above
shape one, exactly for `|t| < s⁻¹` at shape one, and only at zero below shape one. -/
theorem integrable_exp_mul_generalizedNormalMeasure_iff
    (hX : HasLaw X (generalizedNormalMeasure m s p) P) (hs : 0 < s) (hp : 0 < p) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔
      1 < p ∨ p = 1 ∧ |t| < s⁻¹ ∨ p < 1 ∧ t = 0 := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)).trans
      (TauCeti.Probability.integrable_exp_mul_id_generalizedNormalMeasure_iff hs hp m t)

end ProbabilityTheory.HasLaw
