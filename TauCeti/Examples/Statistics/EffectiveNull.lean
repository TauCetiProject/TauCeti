/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.EffectiveNull
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Checks of the effective null

* The effective null can be larger than the null, even among probability measures: on `Bool`, the
  fair Bernoulli law is in the effective null of `{Ber(1/4), Ber(3/4)}`, but not in this set.
* The null `{Ber(1/4)}` does not have this property: the fair law is not in its effective null.
* The restriction of `Q` to a set is in the effective null of `{Q}`: elements of the effective null
  can have a smaller mass than those of the null.
* For the null `{δ_false}` on `Bool`, the function with value `1` at `false` and `∞` at `true` is an
  e-variable `X` with `∫⁻ Y / X ≤ 1` under the fair law for all e-variables `Y`. The fair law with
  the density `X⁻¹` is in the effective null.
* The effective null of the set of all probability measures is the set of the measures of mass at
  most `1`.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.EffectiveNull

/-! ### Two Bernoulli laws -/

/-- The fair Bernoulli law is in the effective null of the Bernoulli laws with parameters `1/4` and
`3/4`, since it is their average. -/
theorem bernoulliMeasure_half_mem_effectiveSet :
    Ber(true, false, half) ∈
      effectiveSet {Ber(true, false, quarter), Ber(true, false, σ quarter)} := by
  have hsum : (2⁻¹ : NNReal) + 2⁻¹ = 1 := by ext; norm_num
  rw [Probability.bernoulliMeasure_eq_smul_add_smul true false (r := half) hsum
    (by norm_num : (half : ℝ) = _ * (quarter : ℝ) + _ * (σ quarter : ℝ))]
  exact convex_effectiveSet _ (subset_effectiveSet (mem_insert _ _))
    (subset_effectiveSet (mem_insert_of_mem _ rfl)) zero_le zero_le (by exact_mod_cast hsum)

/-- The fair Bernoulli law is none of the Bernoulli laws with parameters `1/4` and `3/4`. -/
theorem bernoulliMeasure_half_notMem :
    Ber(true, false, half) ∉ ({Ber(true, false, quarter), Ber(true, false, σ quarter)} :
      Set (Measure Bool)) := by
  have key {p : I} (h : Ber(true, false, half) = Ber(true, false, p)) : (half : ℝ) = p := by
    have h' := congrArg (fun μ : Measure Bool ↦ μ {true}) h
    simp only [bernoulliMeasure_apply_singleton_left _ (by simp : true ≠ false)] at h'
    exact congrArg NNReal.toReal (ENNReal.coe_injective h')
  rintro (h | h) <;> · have := key h; norm_num at this

/-- The fair Bernoulli law is not in the effective null of the Bernoulli law with parameter
`1/4`. -/
theorem bernoulliMeasure_half_notMem_effectiveSet :
    Ber(true, false, half) ∉ effectiveSet {Ber(true, false, quarter)} := by
  rw [effectiveSet_singleton, mem_Iic]
  intro h
  have h' := h {true}
  rw [bernoulliMeasure_apply_singleton_left _ (by simp),
    bernoulliMeasure_apply_singleton_left _ (by simp)] at h'
  have h'' : (half : ℝ) ≤ quarter := by exact_mod_cast h'
  norm_num at h''

/-! ### Loss of mass -/

/-- The restriction of a measure `Q` to a set is in the effective null of `{Q}`. -/
example {𝓧 : Type*} [MeasurableSpace 𝓧] (Q : Measure 𝓧) (A : Set 𝓧) :
    Q.restrict A ∈ effectiveSet {Q} := by
  simpa using Measure.restrict_le_self

/-- For the null `{δ_false}` and the fair law, the measure with density `X⁻¹`, for the e-variable
`X` with values `1` at `false` and `∞` at `true`, is in the effective null. -/
example : Ber(true, false, half).withDensity (fun b ↦ (cond b ∞ 1)⁻¹) ∈
    effectiveSet {Measure.dirac false} := by
  rw [withDensity_inv_mem_effectiveSet_iff (measurable_of_finite _)]
  intro Y hY
  have hY₁ : Y false ≤ 1 := by simpa using hY.lintegral_le_one rfl
  rw [Probability.lintegral_bernoulliMeasure]
  have hhalf : (toNNReal (σ half) : ℝ≥0∞) ≤ 1 := by exact_mod_cast le_one' (t := σ half)
  simpa [ENNReal.smul_def] using mul_le_one hhalf hY₁

/-! ### A large null -/

/-- The effective null of the set of all probability measures is the set of the measures of mass at
most `1`. -/
example {𝓧 : Type*} [MeasurableSpace 𝓧] :
    effectiveSet {μ : Measure 𝓧 | IsProbabilityMeasure μ} = {μ | μ univ ≤ 1} :=
  effectiveSet_eq_of_dirac_mem (fun _ hμ ↦ hμ.measure_univ.le) fun _ ↦
    Measure.dirac.isProbabilityMeasure

end TauCeti.Examples.EffectiveNull
