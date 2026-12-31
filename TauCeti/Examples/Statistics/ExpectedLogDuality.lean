/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Duality
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Examples.InformationTheory.KullbackLeibler.Integral
import TauCeti.Examples.Statistics.EffectiveNull

/-!
# Checks of the duality between expected logarithms and Kullback–Leibler divergences

* For the null `{Q}` and the conditional law `Q[|A]`, the maximal expected logarithm is `-log Q(A)`.
  It is the least Kullback–Leibler integral from `Q[|A]` to the effective null, attained at the
  restriction of `Q` to `A`. The divergence `klDiv` from `Q[|A]` to this restriction is strictly
  smaller, so the duality fails for `klDiv`, which has a correction for the masses.
* For the null `{Ber (1/4), Ber (3/4)}` and the alternative `Ber (1/2)`, the maximal expected
  logarithm is `0`, while the divergences to the two laws of the null are positive. So there is a
  duality gap if the effective null is replaced with the null.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.ExpectedLogDuality

open EffectiveNull

/-! ### A conditional law -/

section Cond

variable {𝓧 : Type*} [MeasurableSpace 𝓧] (Q : Measure 𝓧) {A : Set 𝓧}

/-- For the null `{Q}` and the conditional law of an event `A`, the maximal expected logarithm of an
e-variable is `-log Q(A)`. It is attained by the e-variable `1 / Q(A)` on `A` and `0` elsewhere. -/
theorem maxEVarUtility_log_cond (hA : Q A ≠ 0) (hA_top : Q A ≠ ∞) :
    Q[|A].maxEVarUtility {Q} .log = -ENNReal.log (Q A) := by
  have := cond_isProbabilityMeasure_of_finite hA hA_top
  refine ((Measure.maxEVarUtility_log_le_klIntegral (restrict_mem_effectiveSet Q A)).trans_eq
    (Measure.klIntegral_cond_restrict Q hA hA_top)).antisymm ?_
  have hB := measurableSet_toMeasurable Q A
  have hX : IsEVar ((toMeasurable Q A).indicator fun _ ↦ (Q A)⁻¹) {Q} := by
    refine isEVar_singleton_iff.2 ⟨measurable_const.indicator hB, ?_⟩
    rw [lintegral_indicator_const hB, measure_toMeasurable, ENNReal.inv_mul_cancel hA hA_top]
  refine le_of_eq_of_le ?_ (hX.erealIntegral_le_maxEVarUtility Q[|A] .log)
  have h_ae : ∀ᵐ x ∂Q[|A], x ∈ toMeasurable Q A := by
    rw [ProbabilityTheory.cond, ← Measure.restrict_toMeasurable hA_top]
    exact Measure.ae_smul_measure (ae_restrict_mem hB) _
  rw [erealIntegral_congr_ae (g := fun _ ↦ -ENNReal.log (Q A))]
  · simp
  · filter_upwards [h_ae] with x hx
    simp [hx, ENNReal.log_inv]

/-- Strong duality for the null `{Q}` and the conditional law of an event `A`: the least
Kullback–Leibler integral to the effective null is the maximal expected logarithm. It is attained at
the restriction of `Q` to `A`, which has mass `Q(A)`. If `Q(A)` is `0` or `∞`, then `Q[|A]` is the
zero measure and both sides are `0`. -/
theorem isLeast_klIntegral_cond (A : Set 𝓧) :
    IsLeast (Q[|A].klIntegral '' effectiveSet {Q}) (Q[|A].maxEVarUtility {Q} .log) := by
  by_cases h : Q[|A] = 0
  · rw [h, Measure.maxEVarUtility_zero_left]
    exact ⟨⟨_, restrict_mem_effectiveSet Q A, by simp⟩, forall_mem_image.2 fun _ _ ↦ by simp⟩
  obtain ⟨hA_top, hA⟩ : Q A ≠ ∞ ∧ Q A ≠ 0 := by simpa [cond_eq_zero] using h
  have := cond_isProbabilityMeasure_of_finite hA hA_top
  refine ⟨⟨_, restrict_mem_effectiveSet Q A, ?_⟩,
    forall_mem_image.2 fun _ hμ ↦ Measure.maxEVarUtility_log_le_klIntegral hμ⟩
  rw [Measure.klIntegral_cond_restrict Q hA hA_top, maxEVarUtility_log_cond Q hA hA_top]

/-- Weak duality fails for Mathlib's `klDiv`: if `0 < Q(A) < 1`, the divergence from the conditional
law of `A` to the restriction of `Q` to `A`, which is in the effective null of `{Q}`, is strictly
smaller than the maximal expected logarithm. -/
theorem klDiv_cond_restrict_lt_maxEVarUtility (hA : Q A ≠ 0) (hA_lt : Q A < 1) :
    (klDiv Q[|A] (Q.restrict A) : EReal) < Q[|A].maxEVarUtility {Q} .log := by
  rw [maxEVarUtility_log_cond Q hA hA_lt.ne_top,
    ← Measure.klIntegral_cond_restrict Q hA hA_lt.ne_top]
  exact Measure.klDiv_cond_restrict_lt_klIntegral Q hA hA_lt

end Cond

/-! ### Two Bernoulli laws -/

/-- For the null `{Ber (1/4), Ber (3/4)}` and the alternative `Ber (1/2)`, the maximal expected
logarithm is `0`, since the alternative is in the effective null. -/
theorem maxEVarUtility_log_quarter_symm_quarter :
    Ber(true, false, half).maxEVarUtility
      {Ber(true, false, quarter), Ber(true, false, σ quarter)} .log = 0 :=
  ((Measure.maxEVarUtility_log_le_klIntegral
    bernoulliMeasure_half_mem_effectiveSet).trans_eq (Measure.klIntegral_self _))
    |>.antisymm (Measure.maxEVarUtility_log_nonneg _ (by simp))

/-- The maximal expected logarithm for the null `{Ber (1/4), Ber (3/4)}` and the alternative
`Ber (1/2)` is strictly smaller than the divergence from the alternative to each law of the null. -/
theorem maxEVarUtility_log_lt_klDiv (p : I) (hp : p = quarter ∨ p = σ quarter) :
    Ber(true, false, half).maxEVarUtility
        {Ber(true, false, quarter), Ber(true, false, σ quarter)} .log <
      klDiv Ber(true, false, half) Ber(true, false, p) := by
  rw [maxEVarUtility_log_quarter_symm_quarter, ← Measure.klIntegral_eq_klDiv (by simp)]
  exact KullbackLeiblerIntegralExamples.klIntegral_bernoulliMeasure_half_pos p hp

end TauCeti.Examples.ExpectedLogDuality
