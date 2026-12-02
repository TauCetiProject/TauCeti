/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Stable.ExponentialDomain
public import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.Transforms
import TauCeti.Probability.HasLaw

/-!
# Exponential transforms of random variables with a stable law

This file transfers the exact exponential-integrability domain and the closed moment- and
cumulant-generating functions of scalar stable measures to random variables with those laws.

For a positive-scale non-Gaussian stable law, the exponential domain is reduced to zero unless
the law is fully skewed. At skewness `1` only nonpositive parameters are allowed, while at
skewness `-1` only nonnegative parameters are allowed. Zero-scale and Gaussian stable laws have
all exponential moments. On the allowed half-line, the transforms are expressed using the `S₁`
location `TauCeti.Probability.stableS1Location`.

## References

* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer,
  2020, chapter 1.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory.HasLaw

variable {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega}
  {X : Omega → ℝ} {alpha beta t : ℝ} {s : ℝ≥0} {m : ℝ}

/-- The exact exponential-moment criterion for a random variable with a valid scalar stable law.
Positive-scale non-Gaussian laws allow a nonzero parameter exactly when they are fully skewed and
the parameter points opposite to the skewness. -/
theorem integrable_exp_mul_stableMeasure_iff
    (hX : HasLaw X (stableMeasure alpha beta s m) P) (halpha : alpha ∈ Ioc 0 2)
    (hbeta : |beta| ≤ 1) :
    Integrable (fun omega ↦ Real.exp (t * X omega)) P ↔
      s = 0 ∨ alpha = 2 ∨ t = 0 ∨ |beta| = 1 ∧ beta * t ≤ 0 := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x))
      (stableMeasure alpha beta s m) := by fun_prop
  simpa only [Function.comp_def] using (hX.integrable_comp_iff hmeas).trans
    (TauCeti.Probability.integrable_exp_mul_stableMeasure_iff halpha hbeta s m t)

/-- The exact exponential-integrability domain of a random variable with a valid scalar stable
law. It is all of `ℝ` at zero scale or Gaussian shape, the appropriate closed half-line at full
skewness, and `{0}` otherwise. -/
theorem integrableExpSet_stableMeasure
    (hX : HasLaw X (stableMeasure alpha beta s m) P) (halpha : alpha ∈ Ioc 0 2)
    (hbeta : |beta| ≤ 1) :
    integrableExpSet X P =
      if s = 0 ∨ alpha = 2 then univ else
        if beta = 1 then Iic 0 else if beta = -1 then Ici 0 else {0} :=
  hX.integrableExpSet_eq.trans
    (TauCeti.Probability.integrableExpSet_id_stableMeasure halpha hbeta s m)

/-- The moment-generating function of a random variable with a valid zero-scale stable law is
the exponential transform of its location. -/
theorem mgf_stableMeasure_zero_scale
    (hX : HasLaw X (stableMeasure alpha beta 0 m) P) (halpha : alpha ∈ Ioc 0 2)
    (hbeta : |beta| ≤ 1) (t : ℝ) :
    mgf X P t = Real.exp (m * t) :=
  (hX.mgf_eq t).trans
    (TauCeti.Probability.mgf_id_stableMeasure_zero_scale halpha hbeta m t)

/-- The cumulant-generating function of a random variable with a valid zero-scale stable law is
linear in the transform parameter. -/
theorem cgf_stableMeasure_zero_scale
    (hX : HasLaw X (stableMeasure alpha beta 0 m) P) (halpha : alpha ∈ Ioc 0 2)
    (hbeta : |beta| ≤ 1) (t : ℝ) :
    cgf X P t = m * t :=
  (hX.cgf_eq t).trans
    (TauCeti.Probability.cgf_id_stableMeasure_zero_scale halpha hbeta m t)

/-- The moment-generating function of a shape-two stable random variable is the Gaussian
transform with variance `2 * s ^ 2`. -/
theorem mgf_stableMeasure_two
    (hX : HasLaw X (stableMeasure 2 beta s m) P) (hbeta : |beta| ≤ 1) (t : ℝ) :
    mgf X P t = Real.exp (m * t + (s : ℝ) ^ 2 * t ^ 2) :=
  (hX.mgf_eq t).trans (TauCeti.Probability.mgf_id_stableMeasure_two hbeta s m t)

/-- The cumulant-generating function of a shape-two stable random variable is the Gaussian
quadratic with variance `2 * s ^ 2`. -/
theorem cgf_stableMeasure_two
    (hX : HasLaw X (stableMeasure 2 beta s m) P) (hbeta : |beta| ≤ 1) (t : ℝ) :
    cgf X P t = m * t + (s : ℝ) ^ 2 * t ^ 2 :=
  (hX.cgf_eq t).trans (TauCeti.Probability.cgf_id_stableMeasure_two hbeta s m t)

/-- Away from shape one, the moment-generating function of a fully skewed stable random variable
on its allowed half-line, expressed using its `S₁` location. This includes zero scale and the
Gaussian shape. -/
theorem mgf_stableMeasure_of_ne_one
    (hX : HasLaw X (stableMeasure alpha beta s m) P) (halpha : alpha ∈ Ioc 0 2)
    (halpha1 : alpha ≠ 1) (hbeta : |beta| = 1) (ht : beta * t ≤ 0) :
    mgf X P t = Real.exp (stableS1Location alpha beta s m * t -
      (s * |t|) ^ alpha / Real.cos (Real.pi * alpha / 2)) :=
  (hX.mgf_eq t).trans
    (TauCeti.Probability.mgf_id_stableMeasure_of_ne_one halpha halpha1 hbeta s m ht)

/-- Away from shape one, the cumulant-generating function of a fully skewed stable random
variable on its allowed half-line, expressed using its `S₁` location. -/
theorem cgf_stableMeasure_of_ne_one
    (hX : HasLaw X (stableMeasure alpha beta s m) P) (halpha : alpha ∈ Ioc 0 2)
    (halpha1 : alpha ≠ 1) (hbeta : |beta| = 1) (ht : beta * t ≤ 0) :
    cgf X P t = stableS1Location alpha beta s m * t -
      (s * |t|) ^ alpha / Real.cos (Real.pi * alpha / 2) :=
  (hX.cgf_eq t).trans
    (TauCeti.Probability.cgf_id_stableMeasure_of_ne_one halpha halpha1 hbeta s m ht)

/-- At shape one, the moment-generating function of a fully skewed stable random variable on its
allowed half-line, expressed using its `S₁` location. -/
theorem mgf_stableMeasure_one
    (hX : HasLaw X (stableMeasure 1 beta s m) P) (hbeta : |beta| = 1)
    (ht : beta * t ≤ 0) :
    mgf X P t = Real.exp (stableS1Location 1 beta s m * t -
      2 / Real.pi * beta * s * t * Real.log |t|) :=
  (hX.mgf_eq t).trans (TauCeti.Probability.mgf_id_stableMeasure_one hbeta s m ht)

/-- At shape one, the cumulant-generating function of a fully skewed stable random variable on
its allowed half-line, expressed using its `S₁` location. -/
theorem cgf_stableMeasure_one
    (hX : HasLaw X (stableMeasure 1 beta s m) P) (hbeta : |beta| = 1)
    (ht : beta * t ≤ 0) :
    cgf X P t = stableS1Location 1 beta s m * t -
      2 / Real.pi * beta * s * t * Real.log |t| :=
  (hX.cgf_eq t).trans (TauCeti.Probability.cgf_id_stableMeasure_one hbeta s m ht)

end ProbabilityTheory.HasLaw
