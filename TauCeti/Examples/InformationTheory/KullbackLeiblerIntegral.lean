/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.KullbackLeibler.Integral
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Examples for the Kullback–Leibler integral

* For a probability measure `Q` and an event `A` with `Q A ≠ 0`, the Kullback–Leibler integral from
  the conditional law `Q[|A]` to the restriction of `Q` to `A` is `-log Q(A)`. Mathlib's `klDiv`
  adds the mass correction `Q(A) - 1`, so it is strictly smaller if `Q A < 1`. The dual of the
  expected logarithm is therefore `klIntegral` and not `klDiv`.
* For the null `{Ber (1/4), Ber (3/4)}` and the alternative `Ber (1/2)`, strong duality holds with
  the numeraire `1`. The greatest expected logarithm is `0`, which is the integral from `Ber (1/2)`
  to itself. The integral from `Ber (1/2)` to each of the two laws of the null is positive.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.KullbackLeiblerIntegralExamples

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The integral from a conditional law to the restricted measure is `-log Q(A)`. -/
theorem klIntegral_cond_restrict (Q : Measure 𝓧) [IsFiniteMeasure Q] {A : Set 𝓧} (hA : Q A ≠ 0) :
    klIntegral Q[|A] (Q.restrict A) = -ENNReal.log (Q A) := by
  have : IsProbabilityMeasure Q[|A] := cond_isProbabilityMeasure hA
  have hQA : Q.restrict A = Q[|A].withDensity fun _ ↦ ((Q A)⁻¹)⁻¹ := by
    rw [withDensity_const, ProbabilityTheory.cond, smul_smul, inv_inv,
      ENNReal.mul_inv_cancel hA (measure_ne_top Q A), one_smul]
  rw [hQA, klIntegral_withDensity_inv aemeasurable_const (by simp [measure_ne_top Q A])]
  simp [ENNReal.log_inv]

/-- For the same two measures Mathlib's `klDiv` is strictly smaller than `klIntegral` as soon as
`Q A < 1`. -/
theorem klDiv_cond_restrict_lt_klIntegral (Q : Measure 𝓧) [IsFiniteMeasure Q] {A : Set 𝓧}
    (hA : Q A ≠ 0) (hA_lt : Q A < 1) :
    (klDiv Q[|A] (Q.restrict A) : EReal) < klIntegral Q[|A] (Q.restrict A) := by
  have : IsProbabilityMeasure Q[|A] := cond_isProbabilityMeasure hA
  have h := coe_klDiv_add_measure_univ_eq_klIntegral_add (P := Q[|A]) (μ := Q.restrict A)
  have h_top : klIntegral Q[|A] (Q.restrict A) ≠ ⊤ := by
    simp [klIntegral_cond_restrict Q hA, hA]
  have h_div : klDiv Q[|A] (Q.restrict A) ≠ ∞ := fun h ↦ h_top (klIntegral_eq_top_iff.2 h)
  have hQ : (Q A).toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hA_lt)
  rw [measure_univ, Measure.restrict_apply_univ, EReal.coe_ennreal_one, ← EReal.coe_one,
    ← EReal.coe_ennreal_toReal (measure_ne_top Q A)] at h
  rw [← EReal.coe_ennreal_toReal h_div] at h ⊢
  rw [← EReal.coe_toReal h_top klIntegral_ne_bot] at h ⊢
  norm_cast at h ⊢
  linarith

/-! ### Two Bernoulli laws -/

/-- `Ber (1/2)` is the mean of `Ber (1/4)` and `Ber (3/4)`, so a function with integral at most `1`
for these two laws has integral at most `1` for `Ber (1/2)`. -/
theorem lintegral_bernoulliMeasure_half_le_one {Y : Bool → ℝ≥0∞}
    (h₁ : ∫⁻ b, Y b ∂Ber(true, false, quarter) ≤ 1)
    (h₂ : ∫⁻ b, Y b ∂Ber(true, false, σ quarter) ≤ 1) :
    ∫⁻ b, Y b ∂Ber(true, false, half) ≤ 1 := by
  have h : (2 : ℝ≥0∞) • Ber(true, false, half) =
      Ber(true, false, quarter) + Ber(true, false, σ quarter) := by
    have hq : toNNReal quarter + toNNReal (σ quarter) = 1 := by ext; simp
    rw [Probability.two_smul_bernoulliMeasure_half]
    simp only [bernoulliMeasure_def, symm_symm]
    rw [add_add_add_comm, ← add_smul, ← add_smul, add_comm (toNNReal (σ quarter)), hq, one_smul,
      one_smul]
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [← smul_eq_mul, ← lintegral_smul_measure, h, lintegral_add_measure, mul_one,
    ← one_add_one_eq_two]
  exact add_le_add h₁ h₂

/-- The greatest expected logarithm against the null `{Ber (1/4), Ber (3/4)}`, for the alternative
`Ber (1/2)`, is `0`: the constant `1` is a numeraire. -/
theorem iSup_erealIntegral_log_bernoulliMeasure_eq_zero :
    ⨆ Y ∈ {Y : Bool → ℝ≥0∞ | ∫⁻ b, Y b ∂Ber(true, false, quarter) ≤ 1 ∧
      ∫⁻ b, Y b ∂Ber(true, false, σ quarter) ≤ 1},
      erealIntegral Ber(true, false, half) (fun b ↦ ENNReal.log (Y b)) = 0 := by
  have h := (isGreatest_erealIntegral_log (P := Ber(true, false, half)) (X := 1)
    (𝓔 := {Y : Bool → ℝ≥0∞ | ∫⁻ b, Y b ∂Ber(true, false, quarter) ≤ 1 ∧
      ∫⁻ b, Y b ∂Ber(true, false, σ quarter) ≤ 1}) (fun Y _ ↦ measurable_of_finite Y)
    (by simp) (by simp)
    fun Y hY ↦ by simpa using lintegral_bernoulliMeasure_half_le_one hY.1 hY.2).isLUB.sSup_eq
  rw [sSup_image] at h
  simpa using h

/-- The Kullback–Leibler integral from `Ber (1/2)` to each of the laws `Ber (1/4)` and `Ber (3/4)`
is positive. So there is a duality gap if the minimum is taken over the null only: the minimizer
`Ber (1/2)` is not in it. -/
theorem klIntegral_bernoulliMeasure_half_pos (p : I) (hp : p = quarter ∨ p = σ quarter) :
    0 < klIntegral Ber(true, false, half) Ber(true, false, p) := by
  refine (klIntegral_nonneg (by simp)).lt_of_ne' fun h ↦ ?_
  rw [klIntegral_eq_klDiv (by simp), EReal.coe_ennreal_eq_zero, klDiv_eq_zero_iff] at h
  have h_true := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h
  rcases hp with rfl | rfl <;> norm_num at h_true

end TauCeti.KullbackLeiblerIntegralExamples
