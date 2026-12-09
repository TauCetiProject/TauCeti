/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.InformationTheory.Hellinger.Pi
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# The Hellinger affinity of Gaussian laws

For a variance `v ≠ 0`, the Hellinger affinity of the normal laws `N(a, v)` and `N(b, v)` is
`exp (-(a - b)² / (8v))`: the geometric mean of the two densities is `exp (-(a - b)² / (8v))`
times the density of `N((a + b)/2, v)`, the case `α = 1/2` of
`TauCeti.Probability.gaussianPDFReal_rpow_mul_rpow_one_sub`.

The Gaussian sequence laws `⊗ⱼ N(θⱼ, v)` and `⊗ⱼ N(θ'ⱼ, v)` with `θ - θ'` finitely supported
have the same factors off the support, so their affinity is the finite product of the coordinate
affinities over the support (`TauCeti.hellingerAffinity_infinitePi`), which is
`exp (-∑ⱼ (θⱼ - θ'ⱼ)² / (8v))`.

## Main results

* `TauCeti.hellingerAffinity_gaussianReal`, `TauCeti.sqHellinger_gaussianReal`: the affinity and
  the squared Hellinger distance of two normal laws of a common nonzero variance.
* `TauCeti.hellingerAffinity_infinitePi_gaussianReal_of_variance_ne_zero`,
  `TauCeti.hellingerAffinity_infinitePi_gaussianReal`: the affinity of two Gaussian sequence
  laws whose means differ in finitely many coordinates.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Definition 2.3,
  p. 83 (the Hellinger distance).

The computation for normal laws is adapted from B. Braams, `lean-MSBT`
(<https://github.com/bjbraams/lean-MSBT>), file
`MSBT/DecisionEstimationCoefficient/Divergence.lean` (`gaussianPDFReal_sqrt_mul`,
`hellingerAffinity_gaussianReal`, `sqHellinger_gaussianReal`, there for unit variance).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- The Hellinger affinity of the normal laws `N(a, v)` and `N(b, v)` with `v ≠ 0` is
`exp (-(a - b)² / (8v))`. (For `v = 0` and `a ≠ b` the laws are distinct Dirac masses, of
affinity `0`.) -/
theorem hellingerAffinity_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hellingerAffinity (gaussianReal a v) (gaussianReal b v) =
      Real.exp (-(a - b) ^ 2 / (8 * v)) := by
  have ea := gaussianReal_of_var_ne_zero a hv
  have eb := gaussianReal_of_var_ne_zero b hv
  rw [hellingerAffinity_eq_integral_of_eq_withDensity ea eb
    (measurable_gaussianPDF a v).aemeasurable (measurable_gaussianPDF b v).aemeasurable]
  have h (x : ℝ) : √(gaussianPDFReal a v x * gaussianPDFReal b v x) =
      Real.exp (-(a - b) ^ 2 / (8 * v)) * gaussianPDFReal ((a + b) / 2) v x := by
    have := Probability.gaussianPDFReal_rpow_mul_rpow_one_sub a b v (1 / 2) x
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.mul_rpow (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _), ← Real.sqrt_eq_rpow] at this
    rw [this]
    congr 2 <;> ring
  simp only [toReal_gaussianPDF, h]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- The squared Hellinger distance of the normal laws `N(a, v)` and `N(b, v)` with `v ≠ 0` is
`2 (1 - exp (-(a - b)² / (8v)))`. -/
theorem sqHellinger_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    sqHellinger (gaussianReal a v) (gaussianReal b v) =
      2 * (1 - Real.exp (-(a - b) ^ 2 / (8 * v))) := by
  rw [sqHellinger_def, hellingerAffinity_gaussianReal a b hv]

/-- For a nonzero variance `v`, the Hellinger affinity of two Gaussian sequence laws
`⊗ⱼ N(θⱼ, v)` and `⊗ⱼ N(θ'ⱼ, v)` whose means differ in finitely many coordinates is
`exp (-∑ⱼ (θⱼ - θ'ⱼ)² / (8v))`. -/
theorem hellingerAffinity_infinitePi_gaussianReal_of_variance_ne_zero {ι : Type*} (θ θ' : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (hθ : (Function.support (θ - θ')).Finite) :
    hellingerAffinity (Measure.infinitePi fun j ↦ gaussianReal (θ j) v)
        (Measure.infinitePi fun j ↦ gaussianReal (θ' j) v) =
      Real.exp (-(∑ j ∈ hθ.toFinset, (θ j - θ' j) ^ 2) / (8 * v)) := by
  rw [hellingerAffinity_infinitePi _ _ hθ.toFinset fun j hj ↦ ?_]
  · simp_rw [hellingerAffinity_gaussianReal _ _ hv]
    rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, Pi.sub_apply, ne_eq,
      not_not, sub_eq_zero] at hj
    rw [hj]

/-- For `ε ≠ 0`, the Hellinger affinity of two Gaussian sequence laws `⊗ⱼ N(θⱼ, ε²)` and
`⊗ⱼ N(θ'ⱼ, ε²)` whose means differ in finitely many coordinates is
`exp (-∑ⱼ (θⱼ - θ'ⱼ)² / (8 ε²))`. (For `ε = 0` and `θ ≠ θ'` the laws are mutually singular and
the affinity is `0`.) -/
theorem hellingerAffinity_infinitePi_gaussianReal {ι : Type*} (θ θ' : ι → ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (hθ : (Function.support (θ - θ')).Finite) :
    hellingerAffinity (Measure.infinitePi fun j ↦ gaussianReal (θ j) (ε ^ 2).toNNReal)
        (Measure.infinitePi fun j ↦ gaussianReal (θ' j) (ε ^ 2).toNNReal) =
      Real.exp (-(∑ j ∈ hθ.toFinset, (θ j - θ' j) ^ 2) / (8 * ε ^ 2)) := by
  rw [hellingerAffinity_infinitePi_gaussianReal_of_variance_ne_zero θ θ' (by simp [hε]) hθ,
    Real.coe_toNNReal _ (sq_nonneg ε)]

end TauCeti
