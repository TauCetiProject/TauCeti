/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.KullbackLeibler.Integral
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Injective

/-!
# Examples for the Kullback–Leibler integral

For the null `{Ber (1/4), Ber (3/4)}` and the alternative `Ber (1/2)`, strong duality holds with the
numeraire `1`. The greatest expected logarithm is `0`, which is the integral from `Ber (1/2)` to
itself. The integral from `Ber (1/2)` to each of the two laws of the null is positive.

The conditional law of an event `A` with `0 < Q(A) < 1`, for which the integral to the restriction
of `Q` to `A` and Mathlib's `klDiv` are different, is treated in
`MeasureTheory.Measure.klIntegral_cond_restrict` and
`MeasureTheory.Measure.klDiv_cond_restrict_lt_klIntegral`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.KullbackLeiblerIntegralExamples

/-- `Ber (1/2)` is the mean of `Ber (1/4)` and `Ber (3/4)`, so a function with integral at most `1`
for these two laws has integral at most `1` for `Ber (1/2)`. -/
theorem lintegral_bernoulliMeasure_half_le_one {Y : Bool → ℝ≥0∞}
    (h₁ : ∫⁻ b, Y b ∂Ber(true, false, quarter) ≤ 1)
    (h₂ : ∫⁻ b, Y b ∂Ber(true, false, σ quarter) ≤ 1) :
    ∫⁻ b, Y b ∂Ber(true, false, half) ≤ 1 := by
  have h := Probability.bernoulliMeasure_eq_smul_add_smul true false (p := quarter)
    (q := σ quarter) (r := half) (s := 2⁻¹) (t := 2⁻¹) (by norm_num) (by norm_num)
  rw [h, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  grw [h₁, h₂]
  simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]

/-- The greatest expected logarithm against the null `{Ber (1/4), Ber (3/4)}`, for the alternative
`Ber (1/2)`, is `0`: the constant `1` is a numeraire. -/
theorem iSup_erealIntegral_log_bernoulliMeasure_eq_zero :
    ⨆ Y ∈ {Y : Bool → ℝ≥0∞ | ∫⁻ b, Y b ∂Ber(true, false, quarter) ≤ 1 ∧
      ∫⁻ b, Y b ∂Ber(true, false, σ quarter) ≤ 1},
      erealIntegral Ber(true, false, half) (fun b ↦ ENNReal.log (Y b)) = 0 := by
  have h := (isGreatest_erealIntegral_log (P := Ber(true, false, half)) (X := 1)
    (𝓔 := {Y : Bool → ℝ≥0∞ | ∫⁻ b, Y b ∂Ber(true, false, quarter) ≤ 1 ∧
      ∫⁻ b, Y b ∂Ber(true, false, σ quarter) ≤ 1}) (fun Y _ ↦ (measurable_of_finite Y).aemeasurable)
    (by simp) (by simp)
    fun Y hY ↦ by simpa using lintegral_bernoulliMeasure_half_le_one hY.1 hY.2).isLUB.sSup_eq
  rw [sSup_image] at h
  simpa using h

/-- The Kullback–Leibler integral from `Ber (1/2)` to each of the laws `Ber (1/4)` and `Ber (3/4)`
is positive. So there is a duality gap if the minimum is taken over the null only: the minimizer
`Ber (1/2)` is not in it. -/
theorem klIntegral_bernoulliMeasure_half_pos (p : I) (hp : p = quarter ∨ p = σ quarter) :
    0 < Ber(true, false, half).klIntegral Ber(true, false, p) := by
  refine (Measure.klIntegral_nonneg (by simp)).lt_of_ne' fun h ↦ ?_
  rw [Measure.klIntegral_eq_klDiv (by simp), EReal.coe_ennreal_eq_zero, klDiv_eq_zero_iff,
    TauCeti.Probability.bernoulliMeasure_inj (by simp)] at h
  rcases hp with rfl | rfl <;> · have := congrArg Subtype.val h; norm_num at this

end TauCeti.KullbackLeiblerIntegralExamples
