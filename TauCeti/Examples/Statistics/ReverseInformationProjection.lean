/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Projection
import TauCeti.MeasureTheory.Measure.Decomposition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# Checks of the reverse information projection

The reverse information projection of `P` on a null hypothesis is the measure with density `X⁻¹`
with respect to `P`, for a numeraire `X`. In both examples `P` is a probability measure, and the
mass of the projection can be smaller than `1`.

* For the null `{Q}` and an alternative `P ≪ Q`, a numeraire is the likelihood ratio `dP/dQ`. If `P`
  is the conditional law of `Q` given an event `A`, the projection is the restriction of `Q` to `A`,
  of mass `Q A`.
* For the null `{δ_false}` on `Bool` and the fair Bernoulli law, the function with value `1` at
  `false` and `∞` at `true` is a numeraire. The projection is `δ_false / 2`, of mass `1/2`, which is
  the bound of `TauCeti.withDensity_inv_univ_le`. The alternative is not absolutely continuous with
  respect to it.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.ReverseInformationProjection

/-! ### Conditional laws -/

/-- The projection of the conditional law `Q[|A]` on the null `{Q}` is the restriction of `Q` to
`A`. -/
theorem withDensity_inv_rnDeriv_cond {𝓧 : Type*} [MeasurableSpace 𝓧] (Q : Measure 𝓧)
    [IsFiniteMeasure Q] {A : Set 𝓧} (hA : MeasurableSet A) :
    Q[|A].withDensity (Q[|A].rnDeriv Q)⁻¹ = Q.restrict A := by
  have hdens : Q[|A] = Q.withDensity (A.indicator fun _ ↦ (Q A)⁻¹) := by
    rw [withDensity_indicator hA, withDensity_const, ProbabilityTheory.cond]
  rw [withDensity_inv_rnDeriv cond_absolutelyContinuous]
  refine restrict_congr_set ?_
  have hrn := rnDeriv_withDensity Q (measurable_const.indicator hA (f := fun _ ↦ (Q A)⁻¹))
  rw [← hdens] at hrn
  filter_upwards [hrn] with x hx
  simp [hx]

/-! ### An infinite numeraire -/

/-- The function with value `1` at `false` and `∞` at `true` satisfies the bound on ratios of a
numeraire, for the null `{δ_false}` and the fair Bernoulli law. -/
theorem lintegral_div_le {Y : Bool → ℝ≥0∞} (hY : IsEVar Y {dirac false}) :
    ∫⁻ b, Y b / cond b ∞ 1 ∂Ber(true, false, half) ≤
      Ber(true, false, half) {b | cond b ∞ (1 : ℝ≥0∞) ≠ 0 ∧ cond b ∞ (1 : ℝ≥0∞) ≠ ∞} := by
  have hY₁ : Y false ≤ 1 := by simpa using hY.lintegral_le_one rfl
  have hset : {b | cond b ∞ (1 : ℝ≥0∞) ≠ 0 ∧ cond b ∞ (1 : ℝ≥0∞) ≠ ∞} = {false} := by
    ext b
    cases b <;> simp
  rw [hset, Probability.lintegral_bernoulliMeasure,
    bernoulliMeasure_apply_singleton_right _ (by simp)]
  simpa [ENNReal.smul_def] using mul_le_mul_right hY₁ (2⁻¹ : ℝ≥0∞)

/-- The projection of the fair Bernoulli law on `{δ_false}` is `δ_false / 2`. -/
theorem withDensity_inv_eq :
    Ber(true, false, half).withDensity (fun b ↦ (cond b ∞ 1)⁻¹) = (2⁻¹ : ℝ≥0∞) • dirac false := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, Probability.lintegral_bernoulliMeasure]
  by_cases h : false ∈ s <;> by_cases h' : true ∈ s <;>
    simp [h, h', toNNReal_half, ENNReal.smul_def]

/-- The fair Bernoulli law is not absolutely continuous with respect to its projection on
`{δ_false}`. -/
example : ¬ Ber(true, false, half) ≪
    Ber(true, false, half).withDensity (fun b ↦ (cond b ∞ 1)⁻¹) := by
  rw [absolutelyContinuous_self_withDensity_inv_iff (measurable_of_finite _).aemeasurable, ae_iff]
  simp [toNNReal_half]

/-- The singular part of the fair Bernoulli law with respect to its projection on `{δ_false}` is its
restriction to `{true}`. -/
example : Ber(true, false, half).singularPart
      (Ber(true, false, half).withDensity (fun b ↦ (cond b ∞ 1)⁻¹)) =
    Ber(true, false, half).restrict {true} := by
  rw [singularPart_self_withDensity_inv (measurable_of_finite _).aemeasurable
    (ae_of_all _ fun b ↦ by cases b <;> simp)]
  congr 1
  ext b
  cases b <;> simp

end TauCeti.Examples.ReverseInformationProjection
