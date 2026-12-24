/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Interval
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Minkowski
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Displacements along causal curves in Minkowski space

Along a future-directed causal or timelike curve `s ↦ (t(s), x(s))` on `[a, b]` in Minkowski space
`ℝ × E`, the displacement in space is at most the displacement in time,
`‖x(b) - x(a)‖ ≤ t(b) - t(a)`: the coordinates are absolutely continuous and `‖x'‖ ≤ t'` at almost
every parameter. Along a future-directed timelike piecewise `C¹` curve the inequality is strict:
the curve starts with a timelike velocity, so its first short arc already gains a strict advantage.

## Main results

* `TauCeti.Manifold.norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation`: the
  comparison of displacements. It applies to timelike curves through
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeCurve.isFutureCausalCurve`.
* `TauCeti.Manifold.norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation`: the
  comparison for causal curves on arbitrary parameter intervals.
* `TauCeti.Manifold.norm_snd_sub_lt_of_isFutureTimelikeCurve_minkowskiTimeOrientation`: the strict
  comparison for future-directed timelike curves.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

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

/-- Along a future-directed causal curve on an interval in Minkowski space, the displacement in
space between two parameters is at most the displacement in time. -/
theorem norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn γ s) (hb : b ∈ s) (hc : c ∈ s)
    (hbc : b ≤ c) : ‖(γ c).2 - (γ b).2‖ ≤ (γ c).1 - (γ b).1 := by
  rcases hbc.eq_or_lt with rfl | hbc
  · simp
  · exact norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation
      (isFutureCausalCurveOn_iff.1 h b hb c hc hbc)

/-- **Timelike curves in Minkowski space are slower than light**: along a future-directed timelike
curve, the displacement in space is strictly smaller than the displacement in time. -/
theorem norm_snd_sub_lt_of_isFutureTimelikeCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureTimelikeCurve γ a b) :
    ‖(γ b).2 - (γ a).2‖ < (γ b).1 - (γ a).1 := by
  have hab := h.lt
  obtain ⟨hpw, hright, -⟩ := isFutureTimelikeCurve_minkowskiTimeOrientation_iff.1 h
  -- The right derivative `D` at `a` is timelike, and so are the nearby difference quotients.
  have hdiff : DifferentiableWithinAt ℝ γ (Icc a b) a :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1
      ((hpw.mdifferentiableWithinAt_Ici one_ne_zero ⟨le_rfl, hab⟩).mono Icc_subset_Ici_self)
  have hslope : Tendsto (slope γ a) (𝓝[Ioc a b] a) (𝓝 (derivWithin γ (Icc a b) a)) := by
    simpa only [Icc_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.1 hdiff.hasDerivWithinAt
  have hU : IsOpen {w : ℝ × E | ‖w.2‖ < w.1} := isOpen_lt (by fun_prop) (by fun_prop)
  have := left_nhdsWithin_Ioc_neBot hab
  have hmem : ∀ᶠ s in 𝓝[Ioc a b] a, s ∈ Ioc a b := self_mem_nhdsWithin
  obtain ⟨s, ⟨has, hsb⟩, hs⟩ :=
    (hmem.and (hslope.eventually (hU.mem_nhds (hright a ⟨le_rfl, hab⟩)))).exists
  -- The first arc, from `a` to `s`, gains a strict advantage.
  have h₁ : ‖(γ s).2 - (γ a).2‖ < (γ s).1 - (γ a).1 := by
    have hpos : 0 < (s - a)⁻¹ := inv_pos.2 (sub_pos.2 has)
    rw [slope_def_module, Prod.smul_snd, Prod.smul_fst, norm_smul,
      Real.norm_of_nonneg hpos.le, smul_eq_mul] at hs
    exact lt_of_mul_lt_mul_left hs hpos.le
  rcases hsb.eq_or_lt with rfl | hsb
  · exact h₁
  -- The rest of the curve, from `s` to `b`, is causal.
  have h₂ := norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation
    (h.mono has.le hsb le_rfl).isFutureCausalCurve
  calc ‖(γ b).2 - (γ a).2‖ ≤ ‖(γ b).2 - (γ s).2‖ + ‖(γ s).2 - (γ a).2‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ((γ b).1 - (γ s).1) + ((γ s).1 - (γ a).1) := add_lt_add_of_le_of_lt h₂ h₁
    _ = (γ b).1 - (γ a).1 := by ring

end TauCeti.Manifold
