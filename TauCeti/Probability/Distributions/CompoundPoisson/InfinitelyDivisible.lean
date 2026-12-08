/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.InfinitelyDivisible.Basic

/-!
# Compound Poisson laws are infinitely divisible

Compound Poisson laws with a common jump measure convolve by adding their rates, so the `n`-th
convolution power of `compoundPoissonMeasure r μ` is `compoundPoissonMeasure (n • r) μ`. For a
jump law `μ` that is a probability measure, the compound Poisson law of rate `r / n` is therefore
an `n`-th root of the one of rate `r`, and every compound Poisson law is infinitely divisible.

On a second-countable real inner product space the characteristic function
`exp (r (φ_μ t - 1))` of `compoundPoissonMeasure r μ` is `exp ∫ (e^{i⟪x, t⟫} - 1) d(r • μ)`, the
form in which the finite jump measure `λ = r • μ` enters the Lévy–Khintchine formula.

## Main results

* `TauCeti.Probability.convolutionPower_compoundPoissonMeasure`: the `n`-th convolution power
  of `compoundPoissonMeasure r μ` is `compoundPoissonMeasure (n • r) μ`.
* `TauCeti.Probability.isInfinitelyDivisible_compoundPoissonMeasure`: a compound Poisson law
  whose jump law is a probability measure is infinitely divisible.
* `TauCeti.Probability.charFun_compoundPoissonMeasure_eq_cexp_integral`: the characteristic
  function of a compound Poisson law in terms of the jump measure `r • μ`.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Definition 16.3, p. 369, and Theorem 16.5, p. 370.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Corollary 7.4, p. 150.

The integral form of the characteristic function is that of `charFun_compoundPoisson` in
`CKMA/Probability/InfinitelyDivisible/CompoundPoisson.lean` of B. Braams, `lean-CKMA`,
<https://github.com/bjbraams/lean-CKMA>, which parametrises the law by its jump measure.
-/

public section

open MeasureTheory ProbabilityTheory Complex

open scoped NNReal

namespace TauCeti.Probability

section Monoid

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

/-- The `n`-th convolution power of the compound Poisson law with rate `r` and jump measure `μ`
is the compound Poisson law with rate `n • r` and the same jump measure. -/
theorem convolutionPower_compoundPoissonMeasure (r : ℝ≥0) (μ : Measure α) (n : ℕ) :
    (compoundPoissonMeasure r μ).convolutionPower n = compoundPoissonMeasure (n • r) μ := by
  induction n with
  | zero => rw [Measure.convolutionPower_zero, zero_nsmul, compoundPoissonMeasure_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, compoundPoissonMeasure_conv_compoundPoissonMeasure,
      succ_nsmul]

end Monoid

/-- A compound Poisson law whose jump law is a probability measure is infinitely divisible: the
compound Poisson law with rate `r / n` and the same jump law is an `n`-th root. -/
theorem isInfinitelyDivisible_compoundPoissonMeasure {α : Type*} [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] (r : ℝ≥0) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsInfinitelyDivisible (compoundPoissonMeasure r μ) := by
  refine isInfinitelyDivisible_iff.2 ⟨inferInstance, fun n hn ↦
    ⟨compoundPoissonMeasure (r / n) μ, inferInstance, ?_⟩⟩
  rw [iidSumLaw_eq_convolutionPower, convolutionPower_compoundPoissonMeasure, nsmul_eq_mul,
    mul_div_cancel₀ r (Nat.cast_ne_zero.2 hn.ne')]

/-- The characteristic function of the compound Poisson law with rate `r` and jump law `μ`, in
terms of the jump measure `r • μ`: it is `exp ∫ (e^{i⟪x, t⟫} - 1) d(r • μ)`. -/
theorem charFun_compoundPoissonMeasure_eq_cexp_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (r : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ] (t : E) :
    charFun (compoundPoissonMeasure r μ) t =
      cexp (∫ x, (cexp (inner ℝ x t * I) - 1) ∂(r • μ)) := by
  rw [charFun_compoundPoissonMeasure, integral_smul_nnreal_measure,
    integral_sub (integrable_exp_inner_mul_I t) (integrable_const _), ← charFun_apply]
  simp [NNReal.smul_def]

end TauCeti.Probability
