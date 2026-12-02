/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.AsymmetricLaplace.Moments

import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Observable formulas for asymmetric Laplace random variables

This file transfers the cdf, natural moments, mean, variance, exponential-integrability domain,
moment- and cumulant-generating functions, and characteristic function of the asymmetric Laplace
law to real random variables carrying that law. The law has location `m`, left rate `l`, and right
rate `r`; the two rates are positive for the probability and transform formulas. Natural-power
integrability also includes invalid rates, where the totalized law is zero.

## Main results

* `ProbabilityTheory.HasLaw.measureReal_le_asymmetricLaplaceMeasure` gives the two-branch
  cumulative probability;
* `ProbabilityTheory.HasLaw.integral_pow_sub_asymmetricLaplaceMeasure` and
  `ProbabilityTheory.HasLaw.integral_pow_asymmetricLaplaceMeasure` give every natural moment;
* `ProbabilityTheory.HasLaw.integral_asymmetricLaplaceMeasure` and
  `ProbabilityTheory.HasLaw.variance_asymmetricLaplaceMeasure` give the mean and variance;
* `ProbabilityTheory.HasLaw.integrableExpSet_asymmetricLaplaceMeasure`,
  `ProbabilityTheory.HasLaw.mgf_asymmetricLaplaceMeasure`, and
  `ProbabilityTheory.HasLaw.cgf_asymmetricLaplaceMeasure` give the exact exponential theory;
* `ProbabilityTheory.HasLaw.charFun_map_asymmetricLaplaceMeasure` gives the characteristic
  function of the law of the random variable.

## References

* S. Kotz, T. J. Kozubowski, K. Podgórski, *The Laplace Distribution and Generalizations*,
  Birkhäuser (2001), ch. 3.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {m l r t : ℝ} {n : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-! ### Cumulative probabilities -/

/-- The threshold probability of an asymmetric Laplace random variable is the rising exponential
branch up to its location and the complementary falling exponential branch above it. -/
theorem measureReal_le_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r) (x : ℝ) :
    P.real {ω | X ω ≤ x} =
      if x ≤ m then r / (l + r) * Real.exp (l * (x - m))
      else 1 - l / (l + r) * Real.exp (-(r * (x - m))) := by
  let _ := isProbabilityMeasure_asymmetricLaplaceMeasure hl hr m
  rw [hX.measureReal_le_eq_cdf, cdf_asymmetricLaplaceMeasure_eq hl hr]

/-! ### Moments -/

/-- Every natural power about any real point of an asymmetric Laplace random variable is
integrable, including at invalid rates where the totalized law is zero. -/
theorem integrable_pow_sub_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (c : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (X ω - c) ^ n) P :=
  hX.integrable_fun_comp (TauCeti.Probability.integrable_pow_sub_asymmetricLaplaceMeasure m l r c n)

/-- Every natural raw power of an asymmetric Laplace random variable is integrable, including at
invalid rates where the totalized law is zero. -/
theorem integrable_pow_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P :=
  hX.integrable_fun_comp (TauCeti.Probability.integrable_pow_asymmetricLaplaceMeasure m l r n)

/-- Natural moments about the location of an asymmetric Laplace random variable are binomial
expansions of the moments of its right and left exponential components. -/
theorem integral_pow_sub_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r) (n : ℕ) :
    ∫ ω, (X ω - m) ^ n ∂P =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        ((k.factorial : ℝ) / r ^ k) *
        ((-1 : ℝ) ^ (n - k) * ((n - k).factorial : ℝ) / l ^ (n - k)) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ (x - m) ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_sub_asymmetricLaplaceMeasure hl hr]

/-- Natural raw moments of an asymmetric Laplace random variable are finite double binomial
sums obtained by restoring the location to the centered moments. -/
theorem integral_pow_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r) (n : ℕ) :
    ∫ ω, X ω ^ n ∂P =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * m ^ (n - k) *
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          ((j.factorial : ℝ) / r ^ j) *
          ((-1 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ) / l ^ (k - j))) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_asymmetricLaplaceMeasure hl hr]

/-- An asymmetric Laplace random variable is integrable for every choice of parameters, including
invalid rates where the totalized law is zero. -/
theorem integrable_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) : Integrable X P :=
  hX.integrable (TauCeti.Probability.integrable_id_asymmetricLaplaceMeasure m l r)

/-- The expectation of an asymmetric Laplace random variable is its location plus the difference
of the two exponential means. -/
theorem integral_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r) :
    ∫ ω, X ω ∂P = m + r⁻¹ - l⁻¹ := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_asymmetricLaplaceMeasure hl hr]

/-- The variance of an asymmetric Laplace random variable is the sum of the variances of its two
exponential components. -/
theorem variance_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r) :
    variance X P = (r ^ 2)⁻¹ + (l ^ 2)⁻¹ := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_asymmetricLaplaceMeasure hl hr]

/-! ### Exponential and characteristic transforms -/

/-- An exponential moment of an asymmetric Laplace random variable is integrable exactly between
the negative left rate and the right rate. -/
theorem integrable_exp_mul_asymmetricLaplaceMeasure_iff
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ t ∈ Ioo (-l) r := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)).trans
      (Set.ext_iff.mp (integrableExpSet_id_asymmetricLaplaceMeasure hl hr) t)

/-- The exact exponential-integrability domain of an asymmetric Laplace random variable is the
open interval between the negative left rate and the right rate. -/
theorem integrableExpSet_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r) :
    integrableExpSet X P = Ioo (-l) r := by
  rw [hX.integrableExpSet_eq, integrableExpSet_id_asymmetricLaplaceMeasure hl hr]

/-- The moment-generating function of an asymmetric Laplace random variable on its exact
integrability domain. -/
theorem mgf_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r)
    (htl : -l < t) (htr : t < r) :
    mgf X P t = Real.exp (m * t) * r * l / ((r - t) * (l + t)) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_asymmetricLaplaceMeasure hl hr htl htr]

/-- The cumulant-generating function of an asymmetric Laplace random variable separates into its
location term and the cumulants of its two exponential tails. -/
theorem cgf_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r)
    (htl : -l < t) (htr : t < r) :
    cgf X P t = m * t - Real.log (1 - t / r) - Real.log (1 + t / l) := by
  calc
    cgf X P t = cgf id (asymmetricLaplaceMeasure m l r) t := by
      simp only [cgf]
      rw [← mgf_id_map hX.aemeasurable, hX.map_eq]
    _ = m * t - Real.log (1 - t / r) - Real.log (1 + t / l) :=
      TauCeti.Probability.cgf_id_asymmetricLaplaceMeasure hl hr htl htr

/-- The characteristic function of an asymmetric Laplace random variable. -/
theorem charFun_map_asymmetricLaplaceMeasure
    (hX : HasLaw X (asymmetricLaplaceMeasure m l r) P) (hl : 0 < l) (hr : 0 < r) (t : ℝ) :
    charFun (P.map X) t =
      Complex.exp (Complex.I * m * t) * (r * l) /
        ((r - Complex.I * t) * (l + Complex.I * t)) := by
  rw [hX.map_eq, TauCeti.Probability.charFun_asymmetricLaplaceMeasure hl hr]

end ProbabilityTheory.HasLaw
