/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Topology.MetricSpace.Holder

/-!
# Identification of almost-everywhere limits of bounded derivatives

For uniformly Lipschitz maps on an open set, the
almost-everywhere limit of derivatives in a fixed direction is the directional
derivative of the pointwise limit. Applying this to the vectors of a finite basis
identifies the full Fréchet derivative. On a finite-measure open set, both derivative errors
tend to zero in every finite `eLpNorm`. The directional result applies to the time derivative
in limits of rescaled reduced-length functions.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 9.22.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem ae_fderiv_apply_eq_on_finite_measure
    [IsFiniteMeasure (μ.restrict Ω)] {u : ℕ → E → F} {v : E → F}
    {A : E → F} {L : ℝ≥0} {C : ℝ}
    (hu : ∀ k, LipschitzOnWith L (u k) Ω) (hC : ∀ k x, x ∈ Ω → ‖u k x‖ ≤ C)
    (hlim : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x))) (w : E)
    (hD : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun k ↦ fderiv ℝ (u k) x w) atTop (𝓝 (A x))) :
    (fun x ↦ fderiv ℝ v x w) =ᵐ[μ.restrict Ω] A := by
  have hv := holderOnWith_one.1
    (HolderOnWith.of_tendsto hlim (.of_forall fun k ↦ holderOnWith_one.2 (hu k)))
  have hm k := aestronglyMeasurable_fderiv_apply_const (μ := μ.restrict Ω) ℝ (u k) w
  have hb k := (hu k).ae_norm_fderiv_apply_le ℝ (μ := μ) Ω.isOpen w
  have hAm := aestronglyMeasurable_of_tendsto_ae atTop hm hD
  have hAb := ae_norm_le_of_ae_tendsto hb hD
  have hAi : IntegrableOn A Ω μ := (memLp_top_of_bound hAm _ hAb).integrable le_top
  have hu₁ : Tendsto (fun k ↦ ∫⁻ x in (Ω : Set E), ‖u k x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa only [ofReal_norm] using tendsto_lintegral_norm_of_dominated_convergence
      (fun k ↦ (hu k).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
      (hasFiniteIntegral_const C) (fun k ↦ (ae_restrict_mem Ω.isOpen.measurableSet).mono (hC k))
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono hlim)
  have hD₁ : Tendsto
      (fun k ↦ ∫⁻ x in (Ω : Set E), ‖fderiv ℝ (u k) x w - A x‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa only [ofReal_norm] using tendsto_lintegral_norm_of_dominated_convergence
      hm (hasFiniteIntegral_const ((L : ℝ) * ‖w‖)) hb hD
  have hDirectional {f : E → F} (hf : LipschitzOnWith L f Ω) :
      HasWeakLineDerivOn μ Ω f (fun x ↦ fderiv ℝ f x w) w := by
    have hloc := locallyLipschitzOn_iff_restrict.mpr
      (lipschitzOnWith_iff_restrict.mp hf).locallyLipschitz
    exact hloc.hasWeakFDerivOn_fderiv.hasWeakLineDerivOn w
  have hWeak := hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (hv.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) hAi.locallyIntegrableOn
    (fun k ↦ hDirectional (hu k))
    hu₁ hD₁
  exact (hDirectional hv).ae_eq hWeak

/-- The pointwise limit of uniformly Lipschitz maps has directional derivative equal almost
everywhere to the almost-everywhere limit of the directional derivatives. -/
theorem ae_fderiv_apply_eq_of_lipschitzOnWith_tendsto
    {u : ℕ → E → F} {v A : E → F} {L : ℝ≥0}
    (hu : ∀ k, LipschitzOnWith L (u k) Ω)
    (hlim : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x))) (w : E)
    (hD : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun k ↦ fderiv ℝ (u k) x w) atTop (𝓝 (A x))) :
    (fun x ↦ fderiv ℝ v x w) =ᵐ[μ.restrict Ω] A := by
  rcases (Ω : Set E).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · simp [Filter.EventuallyEq, h]
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hlim x₀ hx₀)).exists_norm_le
  let U (n : ℕ) : Opens E := Ω ⊓ ⟨Metric.ball x₀ n, Metric.isOpen_ball⟩
  have hcover : ⋃ n, (U n : Set E) = (Ω : Set E) := by
    simp only [U, Opens.coe_inf, Opens.coe_mk, ← Set.inter_iUnion, Metric.iUnion_ball_nat,
      Set.inter_univ]
  rw [Filter.EventuallyEq, ← hcover, ae_restrict_iUnion_iff]
  intro n
  have hsub : (U n : Set E) ⊆ Ω := inter_subset_left
  have hball : (U n : Set E) ⊆ Metric.ball x₀ n := inter_subset_right
  have : IsFiniteMeasure (μ.restrict (U n : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono hball).trans_lt measure_ball_lt_top).ne
  have hbound (k : ℕ) (x : E) (hx : x ∈ U n) : ‖u k x‖ ≤ (L : ℝ) * n + C := by
    have hd := (hu k).dist_le_mul x (hsub hx) x₀ hx₀
    calc
      ‖u k x‖ ≤ ‖u k x - u k x₀‖ + ‖u k x₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (u k x - u k x₀) (u k x₀)
      _ ≤ (L : ℝ) * n + C := by
        rw [← dist_eq_norm]
        exact add_le_add (hd.trans (mul_le_mul_of_nonneg_left (hball hx).le L.coe_nonneg))
          (hC _ (Set.mem_range_self k))
  exact ae_fderiv_apply_eq_on_finite_measure (fun k ↦ (hu k).mono hsub) hbound
    (fun x hx ↦ hlim x (hsub hx)) w (ae_mono (Measure.restrict_mono_set μ hsub) hD)

/-- The Fréchet derivative of the pointwise limit of uniformly Lipschitz maps is equal almost
everywhere to the almost-everywhere limit of the derivatives. -/
theorem ae_fderiv_eq_of_lipschitzOnWith_tendsto
    {u : ℕ → E → F} {v : E → F} {A : E → E →L[ℝ] F} {L : ℝ≥0}
    (hu : ∀ k, LipschitzOnWith L (u k) Ω)
    (hlim : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hD : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun k ↦ fderiv ℝ (u k) x) atTop (𝓝 (A x))) :
    fderiv ℝ v =ᵐ[μ.restrict Ω] A := by
  let b := Module.finBasis ℝ E
  have hb (i : Fin (Module.finrank ℝ E)) :
      ∀ᵐ x ∂μ.restrict Ω, fderiv ℝ v x (b i) = A x (b i) :=
    ae_fderiv_apply_eq_of_lipschitzOnWith_tendsto hu hlim (b i)
      (hD.mono fun x hx ↦ (ContinuousLinearMap.apply ℝ F (b i)).continuous.tendsto _ |>.comp hx)
  filter_upwards [ae_all_iff.2 hb] with x hx
  have h : (fderiv ℝ v x).toLinearMap = (A x).toLinearMap := b.ext hx
  exact ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun h y

/-- On a finite-measure open set, a uniform Lipschitz bound and almost-everywhere derivative
convergence imply convergence to the derivative of the pointwise limit in every finite
`eLpNorm`. -/
theorem tendsto_eLpNorm_fderiv_sub_of_lipschitzOnWith
    [IsFiniteMeasure (μ.restrict Ω)] {u : ℕ → E → F} {v : E → F}
    {A : E → E →L[ℝ] F} {L : ℝ≥0}
    (hu : ∀ k, LipschitzOnWith L (u k) Ω)
    (hlim : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hD : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun k ↦ fderiv ℝ (u k) x) atTop (𝓝 (A x)))
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ fderiv ℝ (u k) x - fderiv ℝ v x) p (μ.restrict Ω))
      atTop (𝓝 0) := by
  have heq := ae_fderiv_eq_of_lipschitzOnWith_tendsto hu hlim hD
  refine tendsto_eLpNorm_sub_of_ae_norm_le hp
    (fun k ↦ (measurable_fderiv ℝ (u k)).aestronglyMeasurable)
    (fun k ↦ (hu k).ae_norm_fderiv_le ℝ Ω.isOpen) ?_
  filter_upwards [hD, heq] with x h hx
  simpa only [hx] using h

/-- On a finite-measure open set, a uniform Lipschitz bound and almost-everywhere convergence of
the derivatives in a fixed direction give convergence of that directional error in every
finite `eLpNorm`. -/
theorem tendsto_eLpNorm_fderiv_apply_sub_of_lipschitzOnWith
    [IsFiniteMeasure (μ.restrict Ω)] {u : ℕ → E → F} {v : E → F}
    {A : E → F} {L : ℝ≥0}
    (hu : ∀ k, LipschitzOnWith L (u k) Ω)
    (hlim : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x))) (w : E)
    (hD : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun k ↦ fderiv ℝ (u k) x w) atTop (𝓝 (A x)))
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ fderiv ℝ (u k) x w - fderiv ℝ v x w) p (μ.restrict Ω))
      atTop (𝓝 0) := by
  have heq := ae_fderiv_apply_eq_of_lipschitzOnWith_tendsto hu hlim w hD
  refine tendsto_eLpNorm_sub_of_ae_norm_le hp
    (fun k ↦ aestronglyMeasurable_fderiv_apply_const ℝ (u k) w)
    (fun k ↦ (hu k).ae_norm_fderiv_apply_le ℝ Ω.isOpen w) ?_
  filter_upwards [hD, heq] with x h hx
  simpa only [hx] using h

end TauCeti
