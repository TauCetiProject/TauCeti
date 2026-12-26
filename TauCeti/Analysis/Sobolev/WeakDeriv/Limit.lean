/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Weak derivatives pass to `L¹` limits

The weak-derivative relation of `TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean` is a family of
integral identities against test functions, so it survives any limit that is strong enough to
pass under those integrals.  Convergence in `L¹(Ω)` is enough: a test function and its
directional derivatives are bounded and supported inside `Ω`, so

`∫ (∂_v φ) • uᵢ → ∫ (∂_v φ) • u` and `∫ φ • uᵢ' → ∫ φ • u'`

as soon as `‖uᵢ - u‖_{L¹(Ω)} → 0` and `‖uᵢ' - u'‖_{L¹(Ω)} → 0`.  Local integrability of the two
limits is not automatic from the convergence and is therefore a hypothesis.

This is the step that transports a derivative computation from smooth functions to a general
Sobolev function: the smooth approximations have classical derivatives, and the limit inherits
them weakly.  It is stated for an arbitrary filter of approximations, and with the `L¹` distance
written as a lower Lebesgue integral so that no integrability of the differences is needed.
On a set of finite measure, convergence in `Lᵖ(Ω)` for some `1 ≤ p` implies it.

## Main declarations

* `TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub`: the directional statement.
* `TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub`: the Fréchet statement.
* `TauCeti.hasWeakFDerivOn_of_tendsto_eLpNorm`: the Fréchet statement for `Lᵖ(Ω)` limits,
  `1 ≤ p`, on a set `Ω` of finite measure.
-/

public section

namespace TauCeti

open Filter _root_.MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] {μ : Measure E}
  {Ω : Opens E} {v : E} {ι : Type*} {l : Filter ι}

/-- **Weak directional derivatives pass to `L¹(Ω)` limits.**  If each `uᵢ` has `uᵢ'` as a weak
derivative in the direction `v` on `Ω`, and both families converge in `L¹(Ω)` to locally
integrable limits, then the limit of the derivatives is a weak derivative of the limit. -/
theorem hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub [OpensMeasurableSpace E] [l.NeBot]
    {u u' : ι → E → F} {w w' : E → F}
    (hw : LocallyIntegrableOn w Ω μ) (hw' : LocallyIntegrableOn w' Ω μ)
    (h : ∀ i, HasWeakLineDerivOn μ Ω (u i) (u' i) v)
    (hu : Tendsto (fun i => ∫⁻ x in (Ω : Set E), ‖u i x - w x‖ₑ ∂μ) l (𝓝 0))
    (hu' : Tendsto (fun i => ∫⁻ x in (Ω : Set E), ‖u' i x - w' x‖ₑ ∂μ) l (𝓝 0)) :
    HasWeakLineDerivOn μ Ω w w' v := by
  have : Nonempty ι := nonempty_of_neBot l
  have hcomplete : CompleteSpace F := (h (Classical.arbitrary ι)).completeSpace
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨hcomplete, hw, hw', fun φ => ?_⟩
  obtain ⟨K, hK⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨K', hK'⟩ :=
    (TestFunction.lineDerivCLM ℝ v φ).continuous.bounded_above_of_compact_support
      (TestFunction.lineDerivCLM ℝ v φ).hasCompactSupport
  have hdφ : ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : E → ℝ) =
      fun x => lineDeriv ℝ (φ : E → ℝ) x v :=
    funext fun _ => TestFunction.lineDerivCLM_apply_of_le le_top
  rw [hdφ] at hK'
  have h1 : Tendsto (fun i => ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u i x ∂μ) l
      (𝓝 (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • w x ∂μ)) :=
    MeasureTheory.tendsto_integral_smul_of_tendsto_lintegral_enorm_sub (ae_of_all _ hK')
      (ae_of_all _ fun x hx =>
        lineDeriv_of_notMem_tsupport (fun hm => hx (φ.tsupport_subset hm)) v)
      (Eventually.of_forall fun i =>
        integrable_lineDeriv_smul_of_locallyIntegrableOn (h i).locallyIntegrableOn φ v)
      (integrable_lineDeriv_smul_of_locallyIntegrableOn hw φ v).aestronglyMeasurable hu
  have h2 : Tendsto (fun i => ∫ x, (φ : E → ℝ) x • u' i x ∂μ) l
      (𝓝 (∫ x, (φ : E → ℝ) x • w' x ∂μ)) :=
    MeasureTheory.tendsto_integral_smul_of_tendsto_lintegral_enorm_sub (ae_of_all _ hK)
      (ae_of_all _ fun x hx =>
        image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm))
      (Eventually.of_forall fun i =>
        φ.integrable_smul (h i).locallyIntegrableOn_deriv)
      (φ.integrable_smul hw').aestronglyMeasurable hu'
  refine tendsto_nhds_unique ?_ h2.neg
  simpa only [(h _).integral_lineDeriv_smul_eq_neg_integral_smul φ] using h1

/-- **Weak Fréchet derivatives pass to `L¹(Ω)` limits.**  The Fréchet form of
`TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub`, with the derivatives converging in
the operator norm. -/
theorem hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub [OpensMeasurableSpace E] [l.NeBot]
    {u : ι → E → F} {U : ι → E → E →L[ℝ] F} {w : E → F} {W : E → E →L[ℝ] F}
    (hw : LocallyIntegrableOn w Ω μ) (hW : ∀ v : E, LocallyIntegrableOn (fun x => W x v) Ω μ)
    (h : ∀ i, HasWeakFDerivOn μ Ω (u i) (U i))
    (hu : Tendsto (fun i => ∫⁻ x in (Ω : Set E), ‖u i x - w x‖ₑ ∂μ) l (𝓝 0))
    (hU : Tendsto (fun i => ∫⁻ x in (Ω : Set E), ‖U i x - W x‖ₑ ∂μ) l (𝓝 0)) :
    HasWeakFDerivOn μ Ω w W := by
  rw [hasWeakFDerivOn_iff]
  intro v
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub hw (hW v)
    (fun i => (h i).hasWeakLineDerivOn v) hu ?_
  have hbound : ∀ i, ∫⁻ x in (Ω : Set E), ‖U i x v - W x v‖ₑ ∂μ ≤
      ‖v‖ₑ * ∫⁻ x in (Ω : Set E), ‖U i x - W x‖ₑ ∂μ := by
    intro i
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun x => ?_
    have hle : ‖U i x v - W x v‖ ≤ ‖U i x - W x‖ * ‖v‖ := by
      simpa using (U i x - W x).le_opNorm v
    calc ‖U i x v - W x v‖ₑ ≤ ENNReal.ofReal (‖U i x - W x‖ * ‖v‖) := by
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hle
      _ = ‖v‖ₑ * ‖U i x - W x‖ₑ := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm,
            mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) hbound
  simpa using ENNReal.Tendsto.const_mul (a := ‖v‖ₑ) hU (Or.inr eNorm_ne_top)


/-- **Weak Fréchet derivatives pass to `Lᵖ(Ω)` limits.**  On an open `Ω` of finite measure, if
each `uᵢ` has `Uᵢ` as a weak derivative on `Ω`, and `uᵢ → w` and `Uᵢ → W` in `Lᵖ(Ω)` for some
`1 ≤ p`, then `W` is a weak derivative of `w` on `Ω`. -/
theorem hasWeakFDerivOn_of_tendsto_eLpNorm [OpensMeasurableSpace E] [l.NeBot]
    [IsFiniteMeasure (μ.restrict Ω)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ι → E → F} {U : ι → E → E →L[ℝ] F} {w : E → F} {W : E → E →L[ℝ] F}
    (h : ∀ i, HasWeakFDerivOn μ Ω (u i) (U i))
    (hu : Tendsto (fun i => eLpNorm (u i - w) p (μ.restrict Ω)) l (𝓝 0))
    (hU : Tendsto (fun i => eLpNorm (U i - W) p (μ.restrict Ω)) l (𝓝 0)) :
    HasWeakFDerivOn μ Ω w W := by
  -- Some `uᵢ - w` and `Uᵢ - W` lie in `Lᵖ(Ω) ⊆ L¹(Ω)`, so `w` and `W` are locally integrable.
  obtain ⟨i, hi, hi'⟩ := ((hu.eventually (gt_mem_nhds ENNReal.zero_lt_top)).and
    (hU.eventually (gt_mem_nhds ENNReal.zero_lt_top))).exists
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hw : MemLp (u i - w) p (μ.restrict Ω) := (memLp_iff_eLpNorm_of_pos hp0).2 hi
  have hW : MemLp (U i - W) p (μ.restrict Ω) := (memLp_iff_eLpNorm_of_pos hp0).2 hi'
  refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub ?_ (fun v => ?_) h
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm hp hu) (fun _ => zero_le)
      fun _ => lintegral_eNorm_le_eLpNorm_one)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm hp hU) (fun _ => zero_le)
      fun _ => lintegral_eNorm_le_eLpNorm_one)
  · simpa using (h i).locallyIntegrableOn.sub
      (IntegrableOn.locallyIntegrableOn (hw.integrable hp))
  · convert ((h i).hasWeakLineDerivOn v).locallyIntegrableOn_deriv.sub
      (IntegrableOn.locallyIntegrableOn ((hW.integrable hp).apply_continuousLinearMap v)) using 1
    ext x
    simp

end TauCeti
