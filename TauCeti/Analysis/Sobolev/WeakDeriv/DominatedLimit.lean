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
  have hμ : μ.restrict V ≤ μ.restrict Ω := Measure.restrict_mono_set μ (subset_closure.trans hVΩ)
  have hgV : IntegrableOn g V μ :=
    (hg.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hGV : IntegrableOn G V μ :=
    (hG.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hum (n : ℕ) := (hV n).locallyIntegrableOn.aestronglyMeasurable
  have hUm (n : ℕ) := (hV n).locallyIntegrableOn_deriv.aestronglyMeasurable
  have hug' (n : ℕ) := ae_mono hμ (hug n)
  have hUG' (n : ℕ) := ae_mono hμ (hUG n)
  -- The limits are integrable on `V`, and the convergence holds in `L¹(V)`.
  have hwV : IntegrableOn w V μ := ⟨aestronglyMeasurable_of_tendsto_ae atTop hum (ae_mono hμ hu),
    hasFiniteIntegral_of_dominated_convergence hgV.hasFiniteIntegral hug' (ae_mono hμ hu)⟩
  have hWV : IntegrableOn W V μ := ⟨aestronglyMeasurable_of_tendsto_ae atTop hUm (ae_mono hμ hU),
    hasFiniteIntegral_of_dominated_convergence hGV.hasFiniteIntegral hUG' (ae_mono hμ hU)⟩
  have hwt := tendsto_lintegral_norm_of_dominated_convergence hum hgV.hasFiniteIntegral hug'
    (ae_mono hμ hu)
  have hWt := tendsto_lintegral_norm_of_dominated_convergence hUm hGV.hasFiniteIntegral hUG'
    (ae_mono hμ hU)
  simp only [ofReal_norm] at hwt hWt
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) hwV.locallyIntegrableOn
    (fun v ↦ (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hWV.locallyIntegrableOn)
    hV hwt hWt

end TauCeti
