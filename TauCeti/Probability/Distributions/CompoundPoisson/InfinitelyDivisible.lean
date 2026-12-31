/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
public import TauCeti.Probability.InfinitelyDivisible.Basic

/-!
# Compound Poisson laws are infinitely divisible

Compound Poisson laws with a common jump measure convolve by adding their rates, so the `n`-th
convolution power of `compoundPoissonMeasure r μ` is `compoundPoissonMeasure (n • r) μ`. For a
jump law `μ` that is a probability measure, the compound Poisson law of rate `r / n` is therefore
an `n`-th root of the one of rate `r`, and every compound Poisson law is infinitely divisible.

For the characteristic function in terms of a finite jump intensity, see
`TauCeti.Probability.charFun_compoundPoissonMeasure_cond` in
`TauCeti.Probability.Distributions.CompoundPoisson.Intensity`.

## Main results

* `TauCeti.Probability.isInfinitelyDivisible_compoundPoissonMeasure`: a compound Poisson law
  whose jump law is a probability measure is infinitely divisible.
* `TauCeti.Probability.isInfinitelyDivisible_compoundPoissonMeasure_cond`: a compound Poisson
  law with a finite jump intensity is infinitely divisible.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Definition 16.3, p. 369, and Theorem 16.5, p. 370.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Corollary 7.4, p. 150.

-/

public section

open MeasureTheory ProbabilityTheory Set

open scoped NNReal

namespace TauCeti.Probability

/-- A compound Poisson law whose jump law is a probability measure is infinitely divisible: the
compound Poisson law with rate `r / n` and the same jump law is an `n`-th root. -/
theorem isInfinitelyDivisible_compoundPoissonMeasure {α : Type*} [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] (r : ℝ≥0) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsInfinitelyDivisible (compoundPoissonMeasure r μ) := by
  refine isInfinitelyDivisible_iff.2 ⟨inferInstance, fun n hn ↦
    ⟨compoundPoissonMeasure (r / n) μ, inferInstance, ?_⟩⟩
  rw [iidSumLaw_eq_convolutionPower, convolutionPower_compoundPoissonMeasure, nsmul_eq_mul,
    mul_div_cancel₀ r (Nat.cast_ne_zero.2 hn.ne')]

/-- A compound Poisson law with a finite jump intensity is infinitely divisible. When the
intensity vanishes the law is the point mass at zero. -/
theorem isInfinitelyDivisible_compoundPoissonMeasure_cond {α : Type*} [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] (ν : Measure α) [IsFiniteMeasure ν] :
    IsInfinitelyDivisible (compoundPoissonMeasure (ν univ).toNNReal (cond ν univ)) := by
  by_cases hν : ν univ = 0
  · have hzero : ν = 0 := Measure.measure_univ_eq_zero.mp hν
    have hdirac : compoundPoissonMeasure (ν univ).toNNReal (cond ν univ) = Measure.dirac 0 := by
      simp [hzero]
    rw [hdirac]
    refine isInfinitelyDivisible_iff.2 ⟨inferInstance, fun n _ ↦
      ⟨Measure.dirac 0, inferInstance, ?_⟩⟩
    rw [iidSumLaw_eq_convolutionPower, Measure.convolutionPower_dirac_zero]
  · let _ := cond_isProbabilityMeasure hν
    exact isInfinitelyDivisible_compoundPoissonMeasure _ _

end TauCeti.Probability
