/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo

/-!
# Stieltjes vector measures of absolutely continuous curves

For an absolutely continuous curve on `[a, b]` in a complete normed group, the variation measure
of its finite-horizon Stieltjes vector measure `BoundedVariationOn.vectorMeasureIcc` is the measure
with density the metric derivative on `(a, b]`. In particular it is absolutely continuous with
respect to Lebesgue measure on `[a, b]`, and so is the variation of the whole-line Stieltjes
vector measure of the constant extension of the curve, which agrees with the finite-horizon one.
This is what the Radon–Nikodým property needs in order to produce a Bochner density for the
increments of the curve.

## Main results

* `AbsolutelyContinuousOnInterval.variation_vectorMeasureIcc_eq_withDensity`: the variation
  measure has the metric derivative as its density on `(a, b]`.
* `LipschitzOnWith.variation_vectorMeasureIcc_le`: for a `K`-Lipschitz curve the variation
  measure is at most `K` times Lebesgue measure on `(a, b]`.
* `AbsolutelyContinuousOnInterval.variation_vectorMeasureIcc_absolutelyContinuous` and
  `AbsolutelyContinuousOnInterval.variation_vectorMeasure_IccExtend_absolutelyContinuous`: the
  variation measures of the finite-horizon and of the whole-line Stieltjes vector measure are
  absolutely continuous with respect to Lebesgue measure on `[a, b]`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace AbsolutelyContinuousOnInterval

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {γ : ℝ → E} {a b : ℝ}

/-- The variation measure of the finite-horizon Stieltjes vector measure of an absolutely
continuous curve on `[a, b]` has the metric derivative of the curve as its density on `(a, b]`. -/
theorem variation_vectorMeasureIcc_eq_withDensity (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hBV : BoundedVariationOn γ (Icc a b)) (hab : a ≤ b) :
    (hBV.vectorMeasureIcc hab).variation =
      (volume.restrict (Ioc a b)).withDensity (TauCeti.metricDerivative γ) := by
  have hcont : ContinuousOn γ (Icc a b) := by simpa [uIcc_of_le hab] using hγ.continuousOn
  -- On a subinterval `(c, d]` both measures give the total variation of `γ` on `[c, d]`.
  have hIoc {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
      (hBV.vectorMeasureIcc hab).variation (Ioc c d) =
        ∫⁻ t in Ioc c d, TauCeti.metricDerivative γ t := by
    have hsub : uIcc c d ⊆ uIcc a b := by
      rw [uIcc_of_le hcd, uIcc_of_le hab]
      exact Icc_subset_Icc hac hdb
    have h := (hγ.mono hsub).eVariationOn_eq_lintegral_metricDerivative
    rw [uIcc_of_le hcd, uIoc_of_le hcd] at h
    rw [hBV.variation_vectorMeasureIcc_Ioc hab (fun x hx ↦ (hcont x
      ⟨hac.trans hx.1, hx.2.trans hdb⟩).mono (Icc_subset_Icc_left (hac.trans hx.1))) hac hdb, h]
  have hcarrier : (hBV.vectorMeasureIcc hab).variation.restrict (Ioc a b) =
      (hBV.vectorMeasureIcc hab).variation := by
    rw [← VectorMeasure.variation_restrict measurableSet_Ioc, hBV.vectorMeasureIcc_restrict]
  refine Measure.ext_of_Ioc_finite _ _ ?_ fun s t _ ↦ ?_
  · rw [← hcarrier, Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hIoc le_rfl hab le_rfl
  · rw [← hcarrier, Measure.restrict_apply measurableSet_Ioc,
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc]
    rcases le_total (s ⊔ a) (t ⊓ b) with h | h
    · exact hIoc le_sup_right h inf_le_right
    · simp [Ioc_eq_empty_of_le h]

/-- The variation measure of the finite-horizon Stieltjes vector measure of an absolutely
continuous curve on `[a, b]` is absolutely continuous with respect to Lebesgue measure on
`[a, b]`. -/
theorem variation_vectorMeasureIcc_absolutelyContinuous
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hBV : BoundedVariationOn γ (Icc a b))
    (hab : a ≤ b) : (hBV.vectorMeasureIcc hab).variation ≪ volume.restrict (Icc a b) := by
  rw [hγ.variation_vectorMeasureIcc_eq_withDensity hBV hab]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

/-- The whole-line Stieltjes vector measure of the constant extension
`IccExtend hab (γ ∘ Subtype.val)`, that is of `t ↦ γ (max a (min b t))`, of an absolutely
continuous curve on `[a, b]` has variation absolutely continuous with respect to Lebesgue measure
on `[a, b]`. -/
theorem variation_vectorMeasure_IccExtend_absolutelyContinuous
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b)
    (hF : BoundedVariationOn (IccExtend hab (γ ∘ Subtype.val)) univ) :
    hF.vectorMeasure.variation ≪ volume.restrict (Icc a b) := by
  have hBV : BoundedVariationOn γ (Icc a b) := by
    simpa [uIcc_of_le hab] using hγ.boundedVariationOn
  have hcont : ContinuousOn γ (Icc a b) := by simpa [uIcc_of_le hab] using hγ.continuousOn
  rw [← hF.stieltjesMeasure_eq_vectorMeasure,
    ← hBV.vectorMeasureIcc_eq_stieltjesMeasure_IccExtend hab (hcont a (left_mem_Icc.2 hab))]
  exact hγ.variation_vectorMeasureIcc_absolutelyContinuous hBV hab

end AbsolutelyContinuousOnInterval

/-- The variation measure of the finite-horizon Stieltjes vector measure of a curve that is
`K`-Lipschitz on `[a, b]` is at most `K` times Lebesgue measure on `(a, b]`. -/
theorem LipschitzOnWith.variation_vectorMeasureIcc_le {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {γ : ℝ → E} {a b : ℝ} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc a b))
    (hBV : BoundedVariationOn γ (Icc a b)) (hab : a ≤ b) :
    (hBV.vectorMeasureIcc hab).variation ≤ K • volume.restrict (Ioc a b) := by
  have hac : AbsolutelyContinuousOnInterval γ a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab])
  rw [hac.variation_vectorMeasureIcc_eq_withDensity hBV hab, ENNReal.smul_def,
    ← withDensity_const]
  refine withDensity_mono ?_
  -- The Lipschitz bound on the speed holds on the interior `(a, b)`, which has full measure.
  filter_upwards [TauCeti.ae_restrict_Ioc_mem_Ioo a b] with t ht
  exact hγ.metricDerivative_le (Icc_mem_nhds ht.1 ht.2)
