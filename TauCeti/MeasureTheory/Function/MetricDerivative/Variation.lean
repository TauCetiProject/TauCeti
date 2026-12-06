/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Total variation and the metric speed of absolutely continuous curves

The total variation of an absolutely continuous metric-valued curve equals the integral of its
metric derivative. For curves in finite-dimensional real normed spaces this identifies total
variation with the integral of the norm of the canonical derivative.

For an absolutely continuous curve on `[a, b]` in a complete normed group, the variation measure
of its finite-horizon Stieltjes vector measure `BoundedVariationOn.vectorMeasureIcc` is the measure
with density the metric derivative on `(a, b]`. In particular it is absolutely continuous with
respect to Lebesgue measure on `[a, b]`, which is what the Radon–Nikodým property needs in order
to produce a Bochner density for the increments of the curve.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace eVariationOn

/-- An integral density with respect to any measure that controls distances along a curve also
controls its total variation. -/
theorem le_lintegral_of_edist_le_lintegral {X : Type*} [TopologicalSpace X]
    [WeakPseudoEMetricSpace X] {γ : ℝ → X} {m : ℝ → ℝ≥0∞} {a b : ℝ} {μ : Measure ℝ}
    (h : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, edist (γ s) (γ u) ≤ ∫⁻ t in uIoc s u, m t ∂μ) :
    eVariationOn γ (Icc a b) ≤ ∫⁻ t in Ioc a b, m t ∂μ := by
  let L (s u : ℝ) := ∫⁻ t in Ioc s u, m t ∂μ
  have hadd {s u v : ℝ} (hsu : s ≤ u) (huv : u ≤ v) : L s u + L u v = L s v := by
    dsimp [L]
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc hsu huv]
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  have hsegment (i : ℕ) : edist (γ (u (i + 1))) (γ (u i)) ≤ L (u i) (u (i + 1)) := by
    rw [edist_comm]
    simpa only [L, uIoc_of_le (hu (Nat.le_succ i))] using h _ (hus i) _ (hus (i + 1))
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, L (u i) (u (i + 1)) = L (u 0) (u k) := by
    induction k with
    | zero => simp [L]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hadd (hu (Nat.zero_le k)) (hu (Nat.le_succ k))]
  calc
    ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ≤
        ∑ i ∈ Finset.range n, L (u i) (u (i + 1)) := Finset.sum_le_sum fun i _ ↦ hsegment i
    _ = L (u 0) (u n) := hsum n
    _ ≤ ∫⁻ t in Ioc a b, m t ∂μ := lintegral_mono_set (Ioc_subset_Ioc (hus 0).1 (hus n).2)

end eVariationOn

namespace AbsolutelyContinuousOnInterval

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- The integrated metric derivative of an absolutely continuous curve bounds its total
variation from above. -/
theorem eVariationOn_le_lintegral_metricDerivative (hγ : AbsolutelyContinuousOnInterval γ a b) :
    eVariationOn γ (uIcc a b) ≤ ∫⁻ t in uIoc a b, TauCeti.metricDerivative γ t := by
  rw [uIcc, uIoc]
  apply eVariationOn.le_lintegral_of_edist_le_lintegral
  exact fun s hs u hu ↦ hγ.edist_le_lintegral_metricDerivative hs hu

/-- The cumulative total variation of an absolutely continuous metric-valued curve is an
absolutely continuous real function. -/
theorem absolutelyContinuousOnInterval_variationOnFromTo
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (variationOnFromTo γ (uIcc a b) a) a b := by
  have hBV := hγ.boundedVariationOn'
  have hcontrol {s u : ℝ} (hs : s ∈ uIcc a b) (hu : u ∈ uIcc a b) (hsu : s ≤ u) :
      edist (variationOnFromTo γ (uIcc a b) a s) (variationOnFromTo γ (uIcc a b) a u) ≤
        ∫⁻ t in uIoc s u, TauCeti.metricDerivative γ t := by
    rw [edist_comm, eDist_eq_eNorm_sub,
      variationOnFromTo.sub_right hBV.locallyBoundedVariationOn left_mem_uIcc hu hs,
      variationOnFromTo.eq_of_le _ _ hsu, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((eVariationOn.mono _ inter_subset_left).trans_lt hBV.lt_top).ne]
    refine (eVariationOn.mono _ inter_subset_right).trans ?_
    simpa only [uIcc_of_le hsu] using
      (hγ.mono (uIcc_subset_uIcc hs hu)).eVariationOn_le_lintegral_metricDerivative
  apply TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
    hγ.lintegral_metricDerivative_lt_top.ne
  intro s hs u hu
  rcases le_total s u with hsu | hus
  · exact hcontrol hs hu hsu
  · rw [edist_comm, uIoc_comm]
    exact hcontrol hu hs hus

/-- The cumulative total variation `variationOnFromTo γ (Icc a b) a` of an absolutely continuous
metric-valued curve is an absolutely continuous real function on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_variationOnFromTo_Icc
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (variationOnFromTo γ (Icc a b) a) a b := by
  rcases le_or_gt a b with hab | hba
  · simpa only [uIcc_of_le hab] using hγ.absolutelyContinuousOnInterval_variationOnFromTo
  · rw [Icc_eq_empty_of_lt hba,
      funext (variationOnFromTo.eq_zero_of_subsingleton γ subsingleton_empty a)]
    exact (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Total variation of an absolutely continuous metric-valued curve is its integrated metric
speed, for either orientation of the parameter interval. -/
theorem eVariationOn_eq_lintegral_metricDerivative (hγ : AbsolutelyContinuousOnInterval γ a b) :
    eVariationOn γ (uIcc a b) = ∫⁻ t in uIoc a b, TauCeti.metricDerivative γ t := by
  wlog hab : a ≤ b
  · rw [uIcc_comm a b, uIoc_comm a b]
    exact this hγ.symm (le_of_not_ge hab)
  have hBV := hγ.boundedVariationOn'
  let V := variationOnFromTo γ (uIcc a b) a
  have hV : AbsolutelyContinuousOnInterval V a b :=
    hγ.absolutelyContinuousOnInterval_variationOnFromTo
  have hVmono : MonotoneOn V (uIcc a b) :=
    variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn left_mem_uIcc
  have hnonneg : ∀ᵐ t, t ∈ uIcc a b → 0 ≤ deriv V t := by
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with t hta htb ht
    rw [← derivWithin_of_mem_nhds (TauCeti.uIcc_mem_nhds_of_ne ht hta htb)]
    exact hVmono.derivWithin_nonneg
  have hnonneg' : ∀ᵐ t ∂volume.restrict (uIoc a b), 0 ≤ deriv V t := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hnonneg] with t ht hmem
    exact ht (uIoc_subset_uIcc hmem)
  have hchange : V b - V a = (eVariationOn γ (uIcc a b)).toReal := by
    dsimp [V]
    rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab]
    simp only [uIcc_of_le hab, inter_self]
  have hnormIntegral : (∫⁻ t in uIoc a b, ‖deriv V t‖ₑ) = eVariationOn γ (uIcc a b) := by
    calc
      ∫⁻ t in uIoc a b, ‖deriv V t‖ₑ = ∫⁻ t in uIoc a b, ENNReal.ofReal (deriv V t) := by
        apply lintegral_congr_ae
        filter_upwards [hnonneg'] with t ht
        exact Real.eNorm_eq_ofReal ht
      _ = ENNReal.ofReal (∫ t in a..b, deriv V t) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hV.intervalIntegrable_deriv.def' hnonneg',
          uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
      _ = eVariationOn γ (uIcc a b) := by
        rw [hV.integral_deriv_eq_sub, hchange, ENNReal.ofReal_toReal hBV]
  refine le_antisymm hγ.eVariationOn_le_lintegral_metricDerivative ?_
  rw [← hnormIntegral]
  apply lintegral_mono_ae
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hBV.ae_metricDerivative_le_enorm_deriv_variationOnFromTo] with t ht hmem
  exact ht (uIoc_subset_uIcc hmem)

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {γ : ℝ → F}

/-- In a finite-dimensional real normed space, the total variation of an absolutely continuous
curve equals the integral of the norm of its canonical derivative. -/
theorem eVariationOn_eq_lintegral_enorm_deriv (hγ : AbsolutelyContinuousOnInterval γ a b) :
    eVariationOn γ (uIcc a b) = ∫⁻ t in uIoc a b, ‖deriv γ t‖ₑ := by
  rw [hγ.eVariationOn_eq_lintegral_metricDerivative]
  apply lintegral_congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hγ.boundedVariationOn.ae_metricDerivative_eq_enorm_deriv] with t ht hmem
  exact ht (uIoc_subset_uIcc hmem)

/-- The real integrated speed of an absolutely continuous finite-dimensional curve is its total
variation converted to `ℝ`, on a nonnegative oriented parameter interval. -/
theorem integral_norm_deriv_eq_eVariationOn_toReal
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) :
    ∫ t in a..b, ‖deriv γ t‖ = (eVariationOn γ (uIcc a b)).toReal := by
  calc
    ∫ t in a..b, ‖deriv γ t‖ = ∫ t in uIoc a b, ‖deriv γ t‖ := by
      rw [uIoc_of_le hab, intervalIntegral.integral_of_le hab]
    _ = (∫⁻ t in uIoc a b, ‖deriv γ t‖ₑ).toReal :=
      integral_norm_eq_lintegral_eNorm
        hγ.intervalIntegrable_deriv_of_finiteDimensional.def'.aestronglyMeasurable
    _ = (eVariationOn γ (uIcc a b)).toReal :=
      congrArg ENNReal.toReal hγ.eVariationOn_eq_lintegral_enorm_deriv.symm

end NormedSpace

section StieltjesMeasure

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {γ : ℝ → E}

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

end StieltjesMeasure

end AbsolutelyContinuousOnInterval
