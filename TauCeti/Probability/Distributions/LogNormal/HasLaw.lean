/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.LogNormal.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Random variables with a log-normal law

This file transfers the elementary measure-level theory of the log-normal distribution to random
variables with that law. It records almost-sure positivity, threshold probabilities, real and
natural moments, the mean and variance, and the exact exponential-integrability domain. At zero
log-variance it also gives the moment-generating, cumulant-generating, and characteristic
functions of a random variable almost surely equal to `Real.exp m`.

The formulas follow N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate
Distributions*, vol. 1, 2nd ed., Wiley (1994), ch. 14.
-/

public section

noncomputable section

open MeasureTheory TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory.HasLaw

variable {m : ℝ} {v : ℝ≥0}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

private theorem measureReal_le_eq_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : HasLaw X μ P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = cdf μ x := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real]

/-- A random variable with a log-normal law is almost surely positive, including at zero
log-variance. -/
theorem ae_pos_logNormalMeasure (hX : HasLaw X (logNormalMeasure m v) P) :
    ∀ᵐ ω ∂P, 0 < X ω :=
  hX.ae_iff measurableSet_Ioi.mem |>.2
    (TauCeti.Probability.ae_pos_logNormalMeasure m v)

/-- A log-normal random variable with positive log-variance has the error-function threshold
probability, with value zero at nonpositive thresholds. -/
theorem measureReal_le_of_hasLaw_logNormalMeasure
    (hX : HasLaw X (logNormalMeasure m v) P) (hv : v ≠ 0) (x : ℝ) :
    P.real {ω | X ω ≤ x} =
      if x ≤ 0 then 0 else
        (1 + TauCeti.Real.erf ((Real.log x - m) / √(2 * (v : ℝ)))) / 2 := by
  rw [measureReal_le_eq_cdf hX, TauCeti.Probability.cdf_logNormalMeasure_eq m hv]

grind_pattern measureReal_le_of_hasLaw_logNormalMeasure =>
  HasLaw X (logNormalMeasure m v) P, P.real {ω | X ω ≤ x}, x ≤ 0

/-- At zero log-variance, the threshold probability of a log-normal random variable is the step
function at `exp m`. -/
theorem measureReal_le_of_hasLaw_logNormalMeasure_zero_var
    (hX : HasLaw X (logNormalMeasure m 0) P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = if Real.exp m ≤ x then 1 else 0 := by
  rw [measureReal_le_eq_cdf hX, TauCeti.Probability.cdf_logNormalMeasure_zero_var]

grind_pattern measureReal_le_of_hasLaw_logNormalMeasure_zero_var =>
  HasLaw X (logNormalMeasure m 0) P, P.real {ω | X ω ≤ x}, Real.exp m ≤ x

/-- Every real power of a log-normal random variable is integrable, including negative powers and
the zero-log-variance boundary. -/
theorem integrable_rpow_logNormalMeasure
    (hX : HasLaw X (logNormalMeasure m v) P) (q : ℝ) :
    Integrable (fun ω ↦ X ω ^ q) P :=
  hX.integrable_fun_comp (TauCeti.Probability.integrable_rpow_logNormalMeasure m v q)

/-- The real-power moments of a log-normal random variable, including negative powers and the
zero-log-variance boundary. -/
theorem integral_rpow_logNormalMeasure
    (hX : HasLaw X (logNormalMeasure m v) P) (q : ℝ) :
    ∫ ω, X ω ^ q ∂P = Real.exp (q * m + q ^ 2 * (v : ℝ) / 2) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_logNormalMeasure]

grind_pattern integral_rpow_logNormalMeasure =>
  HasLaw X (logNormalMeasure m v) P, ∫ ω, X ω ^ q ∂P,
  Real.exp (q * m + q ^ 2 * (v : ℝ) / 2)

/-- Every natural power of a log-normal random variable is integrable. -/
theorem integrable_pow_logNormalMeasure
    (hX : HasLaw X (logNormalMeasure m v) P) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P := by
  simpa only [Real.rpow_natCast] using hX.integrable_rpow_logNormalMeasure (n : ℝ)

/-- The natural raw moments of a log-normal random variable. -/
theorem integral_pow_logNormalMeasure
    (hX : HasLaw X (logNormalMeasure m v) P) (n : ℕ) :
    ∫ ω, X ω ^ n ∂P = Real.exp ((n : ℝ) * m + (n : ℝ) ^ 2 * (v : ℝ) / 2) := by
  simpa only [Real.rpow_natCast] using hX.integral_rpow_logNormalMeasure (n : ℝ)

grind_pattern integral_pow_logNormalMeasure =>
  HasLaw X (logNormalMeasure m v) P, ∫ ω, X ω ^ n ∂P,
  Real.exp ((n : ℝ) * m + (n : ℝ) ^ 2 * (v : ℝ) / 2)

/-- A log-normal random variable is integrable for every log-mean and nonnegative log-variance. -/
theorem integrable_logNormalMeasure (hX : HasLaw X (logNormalMeasure m v) P) :
    Integrable X P := by
  simpa only [pow_one] using hX.integrable_pow_logNormalMeasure 1

/-- The expectation of a log-normal random variable is `exp (m + v / 2)`. -/
theorem integral_logNormalMeasure (hX : HasLaw X (logNormalMeasure m v) P) :
    ∫ ω, X ω ∂P = Real.exp (m + (v : ℝ) / 2) := by
  simpa only [pow_one, Nat.cast_one, one_mul, one_pow] using hX.integral_pow_logNormalMeasure 1

grind_pattern integral_logNormalMeasure =>
  HasLaw X (logNormalMeasure m v) P, ∫ ω, X ω ∂P

/-- The variance of a log-normal random variable is
`(exp v - 1) * exp (2 * m + v)`. -/
theorem variance_logNormalMeasure (hX : HasLaw X (logNormalMeasure m v) P) :
    variance X P = (Real.exp (v : ℝ) - 1) * Real.exp (2 * m + (v : ℝ)) := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_logNormalMeasure]

grind_pattern variance_logNormalMeasure =>
  HasLaw X (logNormalMeasure m v) P, variance X P

/-- The exact exponential-integrability domain of a log-normal random variable is all of `ℝ` at
zero log-variance and the nonpositive half-line otherwise. -/
theorem integrableExpSet_logNormalMeasure (hX : HasLaw X (logNormalMeasure m v) P) :
    integrableExpSet X P = if v = 0 then Set.univ else Set.Iic 0 := by
  rw [hX.integrableExpSet_eq]
  by_cases hv : v = 0
  · subst v
    rw [TauCeti.Probability.integrableExpSet_id_logNormalMeasure_zero_var, ite_eq_left rfl]
  · rw [TauCeti.Probability.integrableExpSet_id_logNormalMeasure m hv, ite_eq_right hv]

grind_pattern integrableExpSet_logNormalMeasure =>
  HasLaw X (logNormalMeasure m v) P, integrableExpSet X P

/-- An exponential moment of a log-normal random variable is finite at every rate at zero
log-variance, and exactly at nonpositive rates otherwise. -/
theorem integrable_exp_mul_logNormalMeasure_iff
    (hX : HasLaw X (logNormalMeasure m v) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ v = 0 ∨ t ≤ 0 := by
  have hmem := Set.ext_iff.mp hX.integrableExpSet_logNormalMeasure t
  simpa only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_ite_univ_left, Set.mem_Iic,
    or_iff_not_imp_left] using hmem

grind_pattern integrable_exp_mul_logNormalMeasure_iff =>
  HasLaw X (logNormalMeasure m v) P, Integrable (fun ω ↦ Real.exp (t * X ω)) P, t ≤ 0

/-- The moment-generating function of a zero-log-variance log-normal random variable. -/
theorem mgf_logNormalMeasure_zero_var
    (hX : HasLaw X (logNormalMeasure m 0) P) (t : ℝ) :
    mgf X P t = Real.exp (t * Real.exp m) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_logNormalMeasure_zero_var]

grind_pattern mgf_logNormalMeasure_zero_var =>
  HasLaw X (logNormalMeasure m 0) P, mgf X P t

/-- The cumulant-generating function of a zero-log-variance log-normal random variable. -/
theorem cgf_logNormalMeasure_zero_var
    (hX : HasLaw X (logNormalMeasure m 0) P) (t : ℝ) :
    cgf X P t = t * Real.exp m := by
  rw [cgf, hX.mgf_logNormalMeasure_zero_var, Real.log_exp]

grind_pattern cgf_logNormalMeasure_zero_var =>
  HasLaw X (logNormalMeasure m 0) P, cgf X P t

/-- The characteristic function of a zero-log-variance log-normal random variable. -/
theorem charFun_map_logNormalMeasure_zero_var
    (hX : HasLaw X (logNormalMeasure m 0) P) (t : ℝ) :
    charFun (P.map X) t = Complex.exp (Complex.I * (t : ℂ) * Real.exp m) := by
  rw [hX.map_eq, TauCeti.Probability.charFun_logNormalMeasure_zero_var]

grind_pattern charFun_map_logNormalMeasure_zero_var =>
  HasLaw X (logNormalMeasure m 0) P, charFun (P.map X) t

end ProbabilityTheory.HasLaw
