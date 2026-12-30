/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import TauCeti.MeasureTheory.Group.Convolution.Submultiplicative
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Submultiplicative moments of compound Poisson laws

Let `f ≥ 0` be a measurable real function on an additive monoid with `f (x + y) ≤ K * f x * f y`
for a constant `K`. A compound Poisson law of positive rate with s-finite jump measure integrates
`f` if and only if its jump measure does. The sum of `n + 1` jumps has `E f ≤ K ^ n * m ^ (n + 1)`,
where `m` is the integral of `f` against the jump measure, so the Poisson average over `n` is
bounded by an exponential series.

The functions `x ↦ exp (t * x)`, for every real `t`, and `x ↦ max 1 (|x| ^ p)`, for `p ≥ 0`, on `ℝ`
are examples. For the exponential of an additive function,
`TauCeti.Probability.mgf_compoundPoissonMeasure` computes the integral.

## Main results

* `TauCeti.Probability.integrable_compoundPoissonMeasure_of_le_mul`: a submultiplicative function
  that is integrable for the s-finite jump measure is integrable for the compound Poisson law.
* `TauCeti.Probability.integrable_compoundPoissonMeasure_iff_of_le_mul`: the converse holds at
  positive rate.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 25.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α] {μ : Measure α}
  [SFinite μ] {f : α → ℝ} {K : ℝ}

/-- A measurable `f ≥ 0` with `f (x + y) ≤ K * f x * f y` that is integrable for the s-finite
jump measure is integrable for the compound Poisson law, at every rate. -/
theorem integrable_compoundPoissonMeasure_of_le_mul (r : ℝ≥0) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x + y) ≤ K * f x * f y) (hμ : Integrable f μ) :
    Integrable f (compoundPoissonMeasure r μ) := by
  rw [compoundPoissonMeasure_def, Measure.integrable_bind_iff Measurable.of_discrete.aemeasurable
    hfm.aestronglyMeasurable]
  refine ⟨ae_of_all _ (Measure.integrable_convolutionPower_of_le_mul hfm hf0 hf hμ), ?_⟩
  simp_rw [Real.norm_of_nonneg (hf0 _)]
  -- For `n` jumps the integral is at most `A * M ^ n`, which has a finite Poisson average.
  set m := ∫ x, f x ∂μ
  have hm : 0 ≤ m := integral_nonneg hf0
  set M := |K| * m + 1
  have hM1 : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hf' (x y : α) : f (x + y) ≤ |K| * f x * f y :=
    (hf x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) (hf0 x)) (hf0 y))
  have hpow : Integrable (fun n : ℕ ↦ (f 0 + m) * M ^ n) (poissonMeasure r) :=
    (integrable_poissonMeasure_iff.2 (by
      simpa only [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hM1) _)] using
        (hasSum_pow_poissonMeasure r M).summable)).const_mul _
  refine hpow.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg hf0)]
  cases n with
  | zero =>
    rw [Measure.convolutionPower_zero, integral_dirac' _ _ hfm.stronglyMeasurable]
    simpa using hm
  | succ n =>
    calc ∫ x, f x ∂μ.convolutionPower (n + 1)
        ≤ |K| ^ n * m ^ (n + 1) :=
          Measure.integral_convolutionPower_succ_le_of_le_mul hfm hf0 (abs_nonneg K) hf' hμ n
      _ = m * (|K| * m) ^ n := by ring
      _ ≤ (f 0 + m) * M ^ (n + 1) := by
        gcongr
        · exact add_nonneg (hf0 0) hm
        · exact le_add_of_nonneg_left (hf0 0)
        · exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) n).trans
            (pow_le_pow_right₀ hM1 n.le_succ)

/-- **Submultiplicative moments of a compound Poisson law.** Let `f ≥ 0` be measurable with
`f (x + y) ≤ K * f x * f y`. A compound Poisson law of positive rate with s-finite jump measure
integrates `f` if and only if its jump measure does. -/
theorem integrable_compoundPoissonMeasure_iff_of_le_mul {r : ℝ≥0} (hr : r ≠ 0)
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x + y) ≤ K * f x * f y) :
    Integrable f (compoundPoissonMeasure r μ) ↔ Integrable f μ :=
  ⟨fun h ↦ h.of_compoundPoissonMeasure hr,
    integrable_compoundPoissonMeasure_of_le_mul r hfm hf0 hf⟩

end TauCeti.Probability
