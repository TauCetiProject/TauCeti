/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Interval
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Displacements along causal curves in Minkowski space

Along a future-directed causal or timelike curve `s ↦ (t(s), x(s))` on `[a, b]` in Minkowski space
`ℝ × E`, the displacement in space is at most the displacement in time,
`‖x(b) - x(a)‖ ≤ t(b) - t(a)`: the coordinates are absolutely continuous and `‖x'‖ ≤ t'` at almost
every parameter. Along a future-directed timelike Lipschitz curve the inequality is strict, since
`‖x'‖ < t'` at almost every parameter. This includes the timelike piecewise `C¹` curves, through
`IsFutureTimelikeCurve.isFutureTimelikeLipschitzCurve` in the namespace
`TauCeti.Manifold.LorentzianMetric.TimeOrientation`.

## Main results

* `TauCeti.Manifold.norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation`: the
  comparison of displacements. It applies to timelike curves through
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeCurve.isFutureCausalCurve`.
* `TauCeti.Manifold.norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation`: the
  comparison for causal curves on arbitrary parameter intervals.
* `TauCeti.Manifold.fst_lt_fst_of_isFutureCausalCurve_minkowskiTimeOrientation`: the time
  coordinate increases strictly along causal curves.
* `TauCeti.Manifold.norm_snd_sub_lt_of_isFutureTimelikeLipschitzCurve_minkowskiTimeOrientation`: the
  strict comparison for future-directed timelike Lipschitz curves.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {γ : ℝ → ℝ × E} {a b c : ℝ} {s : Set ℝ}

/-- The displacements of a locally Lipschitz curve in `ℝ × E` in terms of its derivative: the
displacement in the first factor is the integral of the first component of the derivative, and the
displacement in the second factor is at most the integral of the norm of the second component. -/
private theorem displacement_of_locallyLipschitzOn (hab : a ≤ b)
    (hγ : LocallyLipschitzOn (Icc a b) γ) :
    IntervalIntegrable (fun t ↦ (deriv γ t).1) volume a b ∧
      IntervalIntegrable (fun t ↦ ‖(deriv γ t).2‖) volume a b ∧
      ∫ t in a..b, (deriv γ t).1 = (γ b).1 - (γ a).1 ∧
      ‖(γ b).2 - (γ a).2‖ ≤ ∫ t in a..b, ‖(deriv γ t).2‖ := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le hab] at hK
  have h₁ : AbsolutelyContinuousOnInterval (fun t ↦ (γ t).1) a b :=
    (LipschitzWith.prod_fst.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have h₂ : AbsolutelyContinuousOnInterval (fun t ↦ (γ t).2) a b :=
    (LipschitzWith.prod_snd.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have hd : ∀ᵐ t ∂volume.restrict (uIoc a b), HasDerivAt γ (deriv γ t) t := by
    rw [uIoc_of_le hab]
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (hγ.ae_hasDerivAt_Icc.mono fun _ ht ↦ ht.2)
  have hd₁ : deriv (fun t ↦ (γ t).1) =ᵐ[volume.restrict (uIoc a b)] fun t ↦ (deriv γ t).1 :=
    hd.mono fun t ht ↦ by simpa using ht.hasFDerivAt.fst.hasDerivAt.deriv
  have hd₂ : (fun t ↦ ‖deriv (fun t ↦ (γ t).2) t‖) =ᵐ[volume.restrict (uIoc a b)]
      fun t ↦ ‖(deriv γ t).2‖ :=
    hd.mono fun t ht ↦ by simpa using congrArg norm ht.hasFDerivAt.snd.hasDerivAt.deriv
  refine ⟨h₁.intervalIntegrable_deriv.congr_ae hd₁,
    h₂.intervalIntegrable_deriv_of_finiteDimensional.norm.congr_ae hd₂, ?_, ?_⟩
  · rw [← intervalIntegral.integral_congr_ae_restrict hd₁, h₁.integral_deriv_eq_sub]
  · rw [← intervalIntegral.integral_congr_ae_restrict hd₂]
    exact h₂.norm_sub_le_integral_norm_deriv hab

/-- **Causal curves in Minkowski space are at most as fast as light**: the displacement in space is
at most the displacement in time. -/
theorem norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurve γ a b) :
    ‖(γ b).2 - (γ a).2‖ ≤ (γ b).1 - (γ a).1 := by
  obtain ⟨hab, hγ, hv⟩ := isFutureCausalCurve_iff.1 h
  obtain ⟨hi₁, hi₂, h₁, h₂⟩ :=
    displacement_of_locallyLipschitzOn hab.le (isLocallyLipschitzCurveOn_modelSpace_iff.1 hγ)
  rw [← h₁]
  refine h₂.trans (intervalIntegral.integral_mono_ae_restrict hab.le hi₂ hi₁ ?_)
  filter_upwards [hv] with t ht
  rw [curveVelocity_eq_deriv] at ht
  exact ((isFutureCausal_minkowskiTimeOrientation_iff (E := E) _).1 ht).1

/-- Along a future-directed causal curve on an interval in Minkowski space, the displacement in
space between two parameters is at most the displacement in time. -/
theorem norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn γ s) (hb : b ∈ s) (hc : c ∈ s)
    (hbc : b ≤ c) : ‖(γ c).2 - (γ b).2‖ ≤ (γ c).1 - (γ b).1 := by
  rcases hbc.eq_or_lt with rfl | hbc
  · simp
  · exact norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation
      (isFutureCausalCurveOn_iff.1 h b hb c hc hbc)

/-- **The time coordinate increases strictly along causal curves in Minkowski space.** -/
theorem fst_lt_fst_of_isFutureCausalCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurve γ a b) : (γ a).1 < (γ b).1 := by
  obtain ⟨hab, hγ, hv⟩ := isFutureCausalCurve_iff.1 h
  obtain ⟨hi, -, h₁, -⟩ :=
    displacement_of_locallyLipschitzOn hab.le (isLocallyLipschitzCurveOn_modelSpace_iff.1 hγ)
  have hpos : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < (deriv γ t).1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hv] with t ht
    rw [curveVelocity_eq_deriv] at ht
    obtain ⟨hle, hne⟩ := (isFutureCausal_minkowskiTimeOrientation_iff (E := E) _).1 ht
    refine ((norm_nonneg _).trans hle).lt_of_ne fun h0 ↦ hne (Prod.ext h0.symm ?_)
    exact norm_le_zero_iff.1 (hle.trans_eq h0.symm)
  rw [← sub_pos, ← h₁, intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    (by rw [uIoc_of_le hab.le]; exact hpos.mono fun _ ht ↦ ht.le) hi]
  refine ⟨hab, pos_iff_ne_zero.2 fun h0 ↦ ?_⟩
  have : (ae (volume.restrict (Ioc a b))).NeBot := ae_restrict_neBot.2 (by simpa using hab)
  refine frequently_ae_iff.1 (hpos.mono fun _ ht ↦ ht.ne').frequently ?_
  rwa [Measure.restrict_apply' measurableSet_Ioc]

/-- **Timelike curves in Minkowski space are slower than light**: along a future-directed timelike
Lipschitz curve, the displacement in space is strictly smaller than the displacement in time. -/
theorem norm_snd_sub_lt_of_isFutureTimelikeLipschitzCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureTimelikeLipschitzCurve γ a b) :
    ‖(γ b).2 - (γ a).2‖ < (γ b).1 - (γ a).1 := by
  obtain ⟨hab, hγ, hv⟩ := isFutureTimelikeLipschitzCurve_iff.1 h
  obtain ⟨hi₁, hi₂, h₁, h₂⟩ :=
    displacement_of_locallyLipschitzOn hab.le (isLocallyLipschitzCurveOn_modelSpace_iff.1 hγ)
  have hlt : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖(deriv γ t).2‖ < (deriv γ t).1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hv] with t ht
    rw [curveVelocity_eq_deriv] at ht
    exact (isFutureTimelike_minkowskiTimeOrientation_iff (E := E) _).1 ht
  rw [← h₁]
  refine h₂.trans_lt
    (intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hab.le hi₂ hi₁
      (hlt.mono fun _ ht ↦ ht.le) ?_)
  -- The strict inequality holds almost everywhere on an interval of positive length.
  have : (ae (volume.restrict (Ioc a b))).NeBot := ae_restrict_neBot.2 (by simpa using hab)
  exact frequently_ae_iff.1 hlt.frequently

end TauCeti.Manifold
