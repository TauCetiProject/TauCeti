/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.Weak
public import TauCeti.Probability.Process.Empirical.Law
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Measure.Tight.Coercive
import TauCeti.Probability.LargeDeviations.ExponentialChebyshev
import TauCeti.Probability.LargeDeviations.RandomMeasure

/-!
# Exponential tightness of the laws of empirical measures

For a tight finite measure `μ` on a Hausdorff space, the measures `μ.empiricalLaw n` are
exponentially tight at the speed `n + 1` in the topology of weak convergence. If `μ` is a
probability measure, they are the laws of the empirical measures of `n + 1` independent observations
with law `μ`. Every finite measure on a Polish space is tight. This is the step from compact to
closed sets in Sanov's theorem.

A tight finite measure on a Hausdorff space integrates `exp V` for a function `V` with compact
sublevel sets. By the exponential Chebyshev bound, the mass of the set of probability measures
against which the integral of `V` exceeds `r` decays at an exponential rate that tends to infinity
with `r`, and `TauCeti.Probability.isExponentiallyTight_of_lintegral` applies.

## Main results

* `MeasureTheory.IsTightMeasureSet.isExponentiallyTight_empiricalLaw`: exponential tightness for a
  tight finite measure on a Hausdorff space.
* `MeasureTheory.Measure.isExponentiallyTight_empiricalLaw`: the case of a Polish space.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (1998),
  Lemma 6.2.6.
* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  3e9c56282aa894f8ba05cd008cd6d399a2104501, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/Sanov.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- The exponential moment at the speed `n + 1` of the integral of `V` against the empirical
measure, truncated at `r`, is at most the `(n + 1)`-st power of the exponential moment of `V`
under `μ`. -/
private theorem lintegral_exp_min_lintegral_empiricalLaw_le {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {V : X → ℝ≥0∞} (hV : AEMeasurable V μ)
    (r : ℝ≥0) (n : ℕ) :
    ∫⁻ ν, ENNReal.ofReal (Real.exp ((min (r : ℝ≥0∞) (∫⁻ x, V x ∂(ν : Measure X))).toReal /
      ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0))) ∂μ.empiricalLaw n ≤ (∫⁻ x, EReal.exp (V x) ∂μ) ^ (n + 1) := by
  have hexp := hV.lintegral_exp_card_mul_lintegral_empiricalMeasureOfFintype (Fin (n + 1))
  rw [Fintype.card_fin] at hexp
  rw [Measure.empiricalLaw_def]
  refine (lintegral_map_le _ measurable_empiricalMeasureOfFintype.aemeasurable).trans
    ((lintegral_mono fun x ↦ ?_).trans hexp.le)
  set I := ∫⁻ y, V y ∂(empiricalMeasureOfFintype x : Measure X)
  have htop : min (r : ℝ≥0∞) I ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  rw [← EReal.exp_coe, EReal.exp_le_exp_iff]
  calc (((min (r : ℝ≥0∞) I).toReal / ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal)
      = (((n + 1 : ℕ) * min (r : ℝ≥0∞) I : ℝ≥0∞) : EReal) := by
        rw [← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top (by simp) htop), ENNReal.toReal_mul,
          ENNReal.toReal_natCast]
        congr 1
        push_cast
        rw [div_inv_eq_mul, mul_comm]
    _ ≤ ((n + 1 : ℕ) * I : ℝ≥0∞) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (mul_le_mul_right (min_le_right _ _) _)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Exponential tightness in Sanov's theorem.** For a tight finite measure `μ` on a Hausdorff
space, the measures `μ.empiricalLaw n` are exponentially tight at the speed `n + 1`. For a
probability measure they are the laws of the empirical measures of `n + 1` independent
observations. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.isExponentiallyTight_empiricalLaw [T2Space X]
    {μ : Measure X} [IsFiniteMeasure μ] (h : IsTightMeasureSet {μ}) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹) μ.empiricalLaw := by
  obtain ⟨V, hV, hK, hexp⟩ := h.exists_lintegral_exp_le
  have hint : ∫⁻ x, EReal.exp (V x) ∂μ ≠ ∞ := ne_top_of_le_ne_top (by finiteness) (hexp μ rfl)
  set M := (∫⁻ x, EReal.exp (V x) ∂μ).toReal
  have hM : ∫⁻ x, EReal.exp (V x) ∂μ ≤ ENNReal.ofReal (Real.exp M) :=
    (ENNReal.ofReal_toReal hint).symm.trans_le <| ENNReal.ofReal_le_ofReal <|
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp M)
  refine isExponentiallyTight_of_lintegral (fun r ↦ ⟨_, hK r, subset_rfl⟩)
    fun L ↦ ⟨(L + M).toNNReal, ?_⟩
  set r := (L + M).toNNReal
  -- Apply the exponential Chebyshev bound to the integral of `V`, truncated at `r`.
  let f (ν : ProbabilityMeasure X) : ℝ := (min (r : ℝ≥0∞) (∫⁻ x, V x ∂(ν : Measure X))).toReal
  have hf : Measurable f := (measurable_const.min
    ((Measure.measurable_lintegral hV.measurable).comp measurable_subtypeVal)).ennreal_toReal
  have hpos (n : ℕ) : 0 < (n + 1 : ℝ≥0)⁻¹ := by positivity
  have hΛ := ENNReal.limsup_coe_mul_log_le_of_le_ofReal_exp_div (l := atTop) (.of_forall hpos)
    (.of_forall fun n ↦ (lintegral_exp_min_lintegral_empiricalLaw_le hV.measurable.aemeasurable r
      n).trans
      ((pow_le_pow_left hM (n + 1)).trans_eq <| by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        congr 2
        push_cast
        rw [div_inv_eq_mul, mul_comm])) tendsto_const_nhds
  refine (ENNReal.limsup_coe_mul_log_mono (.of_forall fun n ↦ measure_mono fun ν hν ↦ ?_)).trans
    ((limsup_coe_mul_log_measure_le_of_lintegral_exp (.of_forall hpos)
      (.of_forall fun _ ↦ hf.aemeasurable) r).trans ((add_le_add le_rfl hΛ).trans ?_))
  · refine mem_ofPred.2 ?_
    dsimp only [f]
    rw [min_eq_left (mem_ofPred.1 hν).le, ENNReal.coe_toReal]
  · rw [← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith [Real.le_coe_toNNReal (L + M)]

/-- For a finite measure `μ` on a Polish space, the measures `μ.empiricalLaw n` are exponentially
tight at the speed `n + 1`. -/
theorem _root_.MeasureTheory.Measure.isExponentiallyTight_empiricalLaw [PolishSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹) μ.empiricalLaw :=
  isTightMeasureSet_singleton.isExponentiallyTight_empiricalLaw

end TauCeti.Probability
