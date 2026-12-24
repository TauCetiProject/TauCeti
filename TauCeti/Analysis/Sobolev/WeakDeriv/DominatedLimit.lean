/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Dominated convergence for weak derivatives

Let the functions `u n` have weak derivatives `U n` on an open set `Ω`, let `u n` converge almost
everywhere to `w` and `U n` to `W`, and let the functions `‖u n‖` be bounded by one locally
integrable function and the functions `‖U n‖` by another. Then `W` is a weak derivative of `w`
(`TauCeti.hasWeakFDerivOn_of_dominated_convergence`). Only local bounds are asked for, and nothing
is assumed on the limits.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {Ω : Opens E}

/-- The two consequences of dominated convergence that a limit of weak derivatives needs, on a set
`V` with compact closure in `Ω`: the limit is integrable on `V`, and the convergence holds in
`L¹(V)`. -/
private theorem integrableOn_and_tendsto_of_dominated {X G : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [NormedAddCommGroup G] {μ : Measure X} {V Ω : Set X} {f : ℕ → X → G}
    {k : X → G} {b : X → ℝ} (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (hf : ∀ n, AEStronglyMeasurable (f n) (μ.restrict V)) (hb : LocallyIntegrableOn b Ω μ)
    (hfb : ∀ n, ∀ᵐ x ∂μ.restrict Ω, ‖f n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ.restrict Ω, Tendsto (f · x) atTop (𝓝 (k x))) :
    IntegrableOn k V μ ∧ Tendsto (fun n ↦ ∫⁻ x in V, ‖f n x - k x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hμ : μ.restrict V ≤ μ.restrict Ω := Measure.restrict_mono_set μ (subset_closure.trans hVΩ)
  have hbV : IntegrableOn b V μ :=
    (hb.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hfb' (n : ℕ) := ae_mono hμ (hfb n)
  have hlim' := ae_mono hμ hlim
  refine ⟨Integrable.mono' hbV (aestronglyMeasurable_of_tendsto_ae atTop hf hlim') ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hfb', hlim'] with x hx hxl
    exact le_of_tendsto hxl.norm (.of_forall hx)
  · simpa only [ofReal_norm] using
      tendsto_lintegral_norm_of_dominated_convergence hf hbV.hasFiniteIntegral hfb' hlim'

/-- **Dominated convergence for weak derivatives.** If `u n` has the weak derivative `U n` on `Ω`
for every `n`, if `‖u n‖ ≤ g` and `‖U n‖ ≤ G` almost everywhere on `Ω` with `g` and `G` locally
integrable on `Ω`, and if `u n → w` and `U n → W` almost everywhere on `Ω`, then `w` has the weak
derivative `W` on `Ω`. -/
theorem hasWeakFDerivOn_of_dominated_convergence {u : ℕ → E → F} {U : ℕ → E → E →L[ℝ] F}
    {w : E → F} {W : E → E →L[ℝ] F} {g G : E → ℝ} (h : ∀ n, HasWeakFDerivOn μ Ω (u n) (U n))
    (hg : LocallyIntegrableOn g Ω μ) (hG : LocallyIntegrableOn G Ω μ)
    (hug : ∀ n, ∀ᵐ x ∂μ.restrict Ω, ‖u n x‖ ≤ g x)
    (hUG : ∀ n, ∀ᵐ x ∂μ.restrict Ω, ‖U n x‖ ≤ G x)
    (hu : ∀ᵐ x ∂μ.restrict Ω, Tendsto (u · x) atTop (𝓝 (w x)))
    (hU : ∀ᵐ x ∂μ.restrict Ω, Tendsto (U · x) atTop (𝓝 (W x))) :
    HasWeakFDerivOn μ Ω w W := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ ↦ ?_
  have hV (n : ℕ) := (h n).mono (subset_closure.trans hVΩ)
  obtain ⟨hwV, hwt⟩ := integrableOn_and_tendsto_of_dominated hVc hVΩ
    (fun n ↦ (hV n).locallyIntegrableOn.aestronglyMeasurable) hg hug hu
  obtain ⟨hWV, hWt⟩ := integrableOn_and_tendsto_of_dominated hVc hVΩ
    (fun n ↦ (hV n).locallyIntegrableOn_deriv.aestronglyMeasurable) hG hUG hU
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) hwV.locallyIntegrableOn
    (fun v ↦ (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hWV.locallyIntegrableOn)
    hV hwt hWt

end TauCeti
