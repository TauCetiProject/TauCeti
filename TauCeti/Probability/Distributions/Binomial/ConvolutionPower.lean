/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.AtomMixture

/-!
# Convolution powers of Bernoulli laws

The convolution power of the natural-valued Bernoulli law is binomial, and so is every convolution
power of a binomial law. Transport along
`multiplesHom` gives the convolution powers of a law supported on zero and a fixed element
of a measurable additive monoid, as needed for scaled binomial renewal arrival laws.

Mixing an atom at `0` of weight `w` into a law `μ` makes each term of a sum vanish with probability
`w`. The convolution powers of the mixture are therefore the averages of those of `μ` over a
binomial number of terms with success probability `1 - w`
(`MeasureTheory.Measure.convolutionPower_atomMixture_zero`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The `m`-th convolution power of `Bin(n, p)` is `Bin(m * n, p)`: a sum of `m` independent
binomial variables with `n` trials each counts the successes among `m * n` trials. -/
@[simp]
theorem binomial_convolutionPower (n : ℕ) (p : unitInterval) (m : ℕ) :
    (binomial n p).convolutionPower m = binomial (m * n) p := by
  induction m with
  | zero => simp [binomial_zero]
  | succ m ih => rw [Measure.convolutionPower_succ, ih, binomial_conv_binomial, Nat.succ_mul]

/-- The convolution powers of the Bernoulli law are the binomial laws, including the empty
sum at exponent zero. -/
@[simp]
theorem bernoulliMeasure_convolutionPower (p : unitInterval) (n : ℕ) :
    (bernoulliMeasure (1 : ℕ) 0 p).convolutionPower n = binomial n p := by
  rw [← binomial_one_eq_bernoulliMeasure, binomial_convolutionPower, mul_one]

/-- Convolution powers of the law supported on `a` and zero are binomial laws transported
along the map `j ↦ j • a`, including the empty sum at exponent zero. -/
theorem bernoulliMeasure_convolutionPower_multiples {β : Type*} [MeasurableSpace β]
    [AddMonoid β] [MeasurableAdd₂ β]
    (a : β) (p : unitInterval) (n : ℕ) :
    (bernoulliMeasure a 0 p).convolutionPower n = (binomial n p).map (multiplesHom β a) := by
  have hmap : (bernoulliMeasure (1 : ℕ) 0 p).map (multiplesHom β a) =
      bernoulliMeasure a 0 p := by
    simp
  simpa only [bernoulliMeasure_convolutionPower, hmap] using
    (Measure.map_convolutionPower (bernoulliMeasure (1 : ℕ) 0 p)
      (multiplesHom β a) Measurable.of_discrete n).symm

/-- Mixing an atom at `0` of weight `w` into `μ` gives the law of the sum of a Bernoulli number of
terms of law `μ`, with success probability `1 - w`. -/
private theorem bernoulliMeasure_bind_convolutionPower {E : Type*} [MeasurableSpace E]
    [AddMonoid E] [MeasurableAdd₂ E] (μ : Measure E) [SFinite μ] (w : unitInterval) :
    (bernoulliMeasure (1 : ℕ) 0 (unitInterval.symm w)).bind μ.convolutionPower =
      μ.atomMixture 0 w := by
  have h (p : unitInterval) :
      (unitInterval.toNNReal p : ENNReal) = ENNReal.ofReal (p : ℝ) := by
    rw [ENNReal.ofReal, ENNReal.coe_inj]
    ext
    simp [unitInterval.nonneg p]
  ext t ht
  rw [Measure.bind_apply ht (measurable_of_countable _).aemeasurable, bernoulliMeasure_def,
    unitInterval.symm_symm, Measure.atomMixture_def, add_comm]
  simp [ENNReal.smul_def, h, lintegral_add_measure]

/-- **Convolution powers of a law with an added atom at `0`.** If each term of a sum of `n`
independent terms is `0` with probability `w` and has law `μ` otherwise, the number of terms of the
second kind has law `Bin(n, 1 - w)`: the convolution power of the mixture is the binomial mixture of
the convolution powers of `μ`. -/
theorem _root_.MeasureTheory.Measure.convolutionPower_atomMixture_zero {E : Type*}
    [MeasurableSpace E] [AddMonoid E] [MeasurableAdd₂ E] (μ : Measure E) [SFinite μ]
    (w : unitInterval) (n : ℕ) :
    (μ.atomMixture 0 w).convolutionPower n =
      (binomial n (unitInterval.symm w)).bind μ.convolutionPower := by
  rw [← bernoulliMeasure_bind_convolutionPower, Measure.convolutionPower_bind_convolutionPower,
    bernoulliMeasure_convolutionPower]

end TauCeti.Probability
