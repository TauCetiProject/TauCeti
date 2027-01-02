/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.Probability.Cdf

/-!
# The distribution function of a reflected law, almost everywhere

Let `μ` be a probability law on `ℝ`, and let `X` have law `μ`. The distribution function of `-X` is
`1 - cdf μ (-x)` at every point `x` such that `-x` is not an atom of `μ`
(`MeasureTheory.Measure.cdf_neg_of_measure_singleton_eq_zero`). A law has countably many atoms, so
the identity holds almost everywhere for every measure without atoms. If `μ` is symmetric about `0`,
this is the reflection identity `cdf μ (-x) = 1 - cdf μ x`. No assumption on the atoms of `μ` is
needed, so the identities apply to integrals of distribution functions of discrete laws.

## Main results

* `MeasureTheory.Measure.ae_cdf_neg`: the distribution function of the reflected law is
  `1 - cdf μ (-x)` at almost every `x`.
* `MeasureTheory.Measure.ae_cdf_apply_neg_of_isNegInvariant`: for a symmetric law,
  `cdf μ (-x) = 1 - cdf μ x` at almost every `x`.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- The law of `-X` puts mass `1 - cdf μ (-x)` on `(-∞, x]` for almost every `x`, where `μ` is the
law of `X`. The exceptional points are the reflected atoms of `μ`. -/
theorem ae_cdf_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {ρ : Measure ℝ}
    [NullSingletonClass ρ] : ∀ᵐ x ∂ρ, cdf μ.neg x = 1 - cdf μ (-x) := by
  filter_upwards [ae_measure_singleton_eq_zero (μ := ρ) μ.neg] with x hx
  refine cdf_neg_of_measure_singleton_eq_zero ?_
  rwa [neg_apply, Set.neg_singleton] at hx

/-- The distribution function of a law symmetric about `0` satisfies `cdf μ (-x) = 1 - cdf μ x` for
almost every `x`. The exceptional points are the atoms of `μ`. -/
theorem ae_cdf_apply_neg_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] {ρ : Measure ℝ} [NullSingletonClass ρ] :
    ∀ᵐ x ∂ρ, cdf μ (-x) = 1 - cdf μ x := by
  filter_upwards [ae_cdf_neg μ (ρ := ρ)] with x hx
  rw [neg_eq_self] at hx
  linarith

end MeasureTheory.Measure
