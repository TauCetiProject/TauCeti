/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Function.Jacobian.ImageBound
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Absolute continuity, Lusin's property (N) and the Banach–Zarecki theorem

An absolutely continuous curve in a nontrivial real normed space sends Lebesgue-null
subsets of its parameter interval to null sets for any additive Haar measure.
We reparameterize by cumulative variation plus elapsed time. This strictly increasing
parameter has property (N) by the derivative-weighted pushforward formula,
and the curve is Lipschitz in the new parameter.

For real-valued functions, property (N) characterizes absolute continuity among continuous
functions of bounded variation on a compact interval. It lets us discard the exceptional set
in the Jacobian bound for the image measure. In particular a function continuous on `[a, b]`, with
property (N) there and with derivative `0` almost everywhere, is constant on `[a, b]`
(`TauCeti.HasLusinN.eq_of_ae_hasDerivAt_zero`).

## References

* E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, (18.24)–(18.25).
* J. J. Benedetto and W. Czaja, *Integration and Modern Analysis*, Theorem 4.6.2.
-/

public section

open MeasureTheory Set
open scoped Interval

/-- A strictly increasing absolutely continuous substitution has Lusin's property (N)
on the closed interval. -/
private theorem AbsolutelyContinuousOnInterval.hasLusinN_of_strictMonoOn
    {θ : ℝ → ℝ} {a b : ℝ}
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hm : StrictMonoOn θ (Icc a b)) :
    TauCeti.HasLusinN θ (Icc a b) := by
  refine TauCeti.hasLusinN_def.mpr fun t ht h0 ↦ ?_
  rcases le_or_gt a b with hab | hba
  · obtain ⟨u, htu, hu, hum, hue⟩ :=
      exists_measurable_superset_of_subset volume ht measurableSet_Icc
    refine measure_mono_null (image_mono htu) ?_
    have him := hum.image_of_monotoneOn (hm.monotoneOn.mono hu)
    have hsub := (image_mono hu).trans hm.monotoneOn.image_Icc_subset
    rw [← Measure.restrict_eq_self volume hsub,
      ← hθ.map_withDensity_deriv_of_monotoneOn hab hm.monotoneOn,
      Measure.map_apply_of_aemeasurable (TauCeti.aemeasurable_withDensity_deriv θ _) him]
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply' measurableSet_Icc, hm.injOn.preimage_image_inter hu, hue, h0]
  · simp [subset_empty_iff.mp (ht.trans (Icc_eq_empty_of_lt hba).le)]

namespace TauCeti

variable {f : ℝ → ℝ} {a b : ℝ}

/-- An absolutely continuous curve in a nontrivial real normed
space has Lusin's property (N) for any additive Haar measure on the target. -/
theorem _root_.AbsolutelyContinuousOnInterval.hasLusinN
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {f : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) (ν : Measure E := by volume_tac)
    [ν.IsAddHaarMeasure] : HasLusinN f (uIcc a b) volume ν := by
  wlog hab : a ≤ b
  · rw [uIcc_comm]
    exact this hf.symm ν (le_of_not_ge hab)
  by_cases h : ν (f '' uIcc a b) = 0
  · exact hasLusinN_def.mpr fun _ ht _ ↦ measure_mono_null (image_mono ht) h
  have := ν.finiteDimensional_of_isCompact_measure_ne_zero ℝ
    (isCompact_uIcc.image_of_continuousOn hf.continuousOn) h
  have hb := hf.boundedVariationOn
  have hc := hf.continuousOn
  rw [uIcc_of_le hab] at hb hc ⊢
  let τ := fun x ↦ variationOnFromTo f (Icc a b) a x + (x - a)
  have hac : AbsolutelyContinuousOnInterval τ a b :=
    (hb.absolutelyContinuousOnInterval_iff_variationOnFromTo_add_sub hab).mp hf
  have hm : StrictMonoOn τ (Icc a b) :=
    hb.locallyBoundedVariationOn.strictMonoOn_variationOnFromTo_add_sub (left_mem_Icc.mpr hab)
  have hτ := hac.hasLusinN_of_strictMonoOn hm
  -- The original function is Lipschitz in this new parameter.
  obtain ⟨_, -, hστ, -, -, hlip⟩ :=
    hb.exists_lipschitzOnWith_one_comp_inverse_variationOnFromTo_add_sub hc
  have hdim : Module.finrank ℝ ℝ ≤ Module.finrank ℝ E := by
    rw [Module.finrank_self]
    exact Module.finrank_pos
  refine ((hlip.hasLusinN hdim volume ν).comp hτ ?_).congr (hστ.eqOn.comp_left (g := f))
  rw [← hb.image_variationOnFromTo_add_sub_Icc hc]
  exact mapsTo_image _ _

/-- **Banach–Zarecki theorem.** A real function is absolutely continuous on a compact
interval exactly when it is continuous, of bounded variation and has Lusin's property (N)
there, in either orientation. -/
theorem absolutelyContinuousOnInterval_iff_hasLusinN :
    AbsolutelyContinuousOnInterval f a b ↔
      ContinuousOn f (uIcc a b) ∧ BoundedVariationOn f (uIcc a b) ∧ HasLusinN f (uIcc a b) := by
  refine ⟨fun h ↦ ⟨h.continuousOn, h.boundedVariationOn, h.hasLusinN⟩, fun ⟨hc, hb, hn⟩ ↦ ?_⟩
  refine absolutelyContinuousOnInterval_of_edist_le_lintegral (m := fun x ↦ ‖deriv f x‖ₑ)
    ?_ fun x hx y hy ↦ ?_
  · rw [setLIntegral_congr uIoc_ae_eq_interval]
    rw [← Icc_min_max] at hb ⊢
    exact ((lintegral_enorm_deriv_le_eVariationOn f _ _).trans_lt hb.lt_top).ne
  have hsub := uIcc_subset_uIcc hx hy
  have hd : ∀ᵐ z ∂volume.restrict (uIcc x y), DifferentiableAt ℝ f z :=
    (ae_restrict_iff' measurableSet_uIcc).mpr (hb.mono hsub).ae_differentiableAt_of_mem_uIcc
  rw [setLIntegral_congr uIoc_ae_eq_interval]
  refine le_trans ?_ ((hn.mono hsub).volume_image_le_lintegral_enorm_deriv hd)
  rw [edist_comm, edist_dist, Real.dist_eq, ← Real.volume_interval]
  exact measure_mono (intermediate_value_uIcc (hc.mono hsub))

/-- A function continuous on `[a, b]`, with Lusin's property (N) on `[a, b]` and with derivative
`0` at almost every point of `[a, b]`, is constant on `[a, b]`. -/
theorem HasLusinN.eq_of_ae_hasDerivAt_zero (hn : HasLusinN f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (h0 : ∀ᵐ x, x ∈ Icc a b → HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  have h0' : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt f 0 x :=
    (ae_restrict_iff' measurableSet_Icc).2 h0
  -- the image of `[a, b]` is null, and it contains the interval between `f a` and `f x`
  have himage : volume (f '' Icc a b) = 0 := by
    refine le_antisymm ((hn.volume_image_le_lintegral_enorm_deriv
      (h0'.mono fun _ hd ↦ hd.differentiableAt)).trans_eq ?_) bot_le
    rw [lintegral_congr_ae (h0'.mono fun _ hd ↦ by rw [hd.deriv, eNorm_zero]), lintegral_zero]
  have hax : uIcc a x ⊆ Icc a b := uIcc_subset_Icc (left_mem_Icc.2 (hx.1.trans hx.2)) hx
  have hvol := measure_mono_null ((intermediate_value_uIcc (hc.mono hax)).trans (image_mono hax))
    himage
  rw [Real.volume_interval, ENNReal.ofReal_eq_zero] at hvol
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hvol)

end TauCeti
