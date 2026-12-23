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
every parameter.

## Main results

* `TauCeti.Manifold.norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation` and
  `TauCeti.Manifold.norm_snd_sub_le_of_isFutureTimelikeCurve_minkowskiTimeOrientation`: the
  comparison of displacements.
* `TauCeti.Manifold.norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation`: the
  comparison for causal curves on arbitrary parameter intervals.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {γ : ℝ → ℝ × E} {a b c : ℝ} {s : Set ℝ}

/-- **Causal curves in Minkowski space are at most as fast as light**: the displacement in space is
at most the displacement in time. -/
theorem norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurve γ a b) :
    ‖(γ b).2 - (γ a).2‖ ≤ (γ b).1 - (γ a).1 := by
  obtain ⟨hab, hγ, hv⟩ := isFutureCausalCurve_iff.1 h
  have hlip := isLocallyLipschitzCurveOn_modelSpace_iff.1 hγ
  obtain ⟨K, hK⟩ := hlip.exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le hab.le] at hK
  have h₁ : AbsolutelyContinuousOnInterval (fun t ↦ (γ t).1) a b :=
    (LipschitzWith.prod_fst.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have h₂ : AbsolutelyContinuousOnInterval (fun t ↦ (γ t).2) a b :=
    (LipschitzWith.prod_snd.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  refine (h₂.norm_sub_le_integral_norm_deriv hab.le).trans ?_
  rw [← h₁.integral_deriv_eq_sub]
  refine intervalIntegral.integral_mono_ae_restrict hab.le
    h₂.intervalIntegrable_deriv_of_finiteDimensional.norm h₁.intervalIntegrable_deriv ?_
  filter_upwards [hv, hlip.ae_hasDerivAt_Icc] with t ht ⟨_, hd⟩
  have hd₁ : HasDerivAt (fun t ↦ (γ t).1) (deriv γ t).1 t := by
    simpa using hd.hasFDerivAt.fst.hasDerivAt
  have hd₂ : HasDerivAt (fun t ↦ (γ t).2) (deriv γ t).2 t := by
    simpa using hd.hasFDerivAt.snd.hasDerivAt
  rw [curveVelocity_eq_deriv] at ht
  rw [hd₁.deriv, hd₂.deriv]
  exact ((isFutureCausal_minkowskiTimeOrientation_iff (E := E) _).1 ht).1

/-- Along a future-directed timelike curve in Minkowski space, the displacement in space is at most
the displacement in time. -/
theorem norm_snd_sub_le_of_isFutureTimelikeCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureTimelikeCurve γ a b) :
    ‖(γ b).2 - (γ a).2‖ ≤ (γ b).1 - (γ a).1 :=
  norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation h.isFutureCausalCurve

/-- Along a future-directed causal curve on an interval in Minkowski space, the displacement in
space between two parameters is at most the displacement in time. -/
theorem norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn γ s) (hb : b ∈ s) (hc : c ∈ s)
    (hbc : b ≤ c) : ‖(γ c).2 - (γ b).2‖ ≤ (γ c).1 - (γ b).1 := by
  rcases hbc.eq_or_lt with rfl | hbc
  · simp
  · exact norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation
      (isFutureCausalCurveOn_iff.1 h b hb c hc hbc)

end TauCeti.Manifold
