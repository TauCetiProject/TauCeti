/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family

/-!
# Pointwise inner products of the slices of a form on a product

A smooth form `σ` on a product `N × M` is read as the family of its slices `σ_p = ι_p^* σ`, the
forms on `M` pulled back along the inclusions `ι_p : y ↦ (p, y)`. On a manifold `M` with a
continuous Riemannian metric, the pointwise inner product `⟨σ_p, τ_p⟩_y`
(`TauCeti.alternatingFormInner`) of the slices of two smooth forms is jointly continuous in the
parameter `p` and the point `y`
(`TauCeti.SmoothForm.continuous_alternatingFormInner_mpullback_prodMk`). The slices form continuous
sections of the bundle of forms on `M` along the projection `(p, y) ↦ y`
(`TauCeti.SmoothForm.contMDiff_mpullback_prodMk`), and the inner product of such sections is
continuous (`ContMDiff.alternatingFormInner_bundle`).

For a time-dependent family, a smooth form `σ` on `ℝ × M`, this joint continuity bounds the
velocities `∂_t σ_t` (`TauCeti.SmoothForm.timeDeriv`) uniformly on compact sets of times when `M`
is compact. So the integrated inner product with a fixed smooth form `θ` can be differentiated
under the integral sign: for every finite measure `μ` on a compact `M`,

`d/dt ∫_M ⟨σ_t, θ⟩ dμ = ∫_M ⟨∂_t σ_t, θ⟩ dμ`

(`TauCeti.SmoothForm.hasDerivAt_integral_alternatingFormInner_mpullback_prodMk`). With the
Riemannian volume as `μ` this is the derivative of the `L²` pairing of the slices with `θ`, which is
how a time derivative passes through the harmonic projection of the slices.

## Main results

* `TauCeti.SmoothForm.continuous_alternatingFormInner_mpullback_prodMk`: the inner product of the
  slices of two smooth forms on `N × M` is jointly continuous.
* `TauCeti.SmoothForm.hasDerivAt_integral_alternatingFormInner_mpullback_prodMk`: the integrated
  inner product of the slices of a smooth form on `ℝ × M` with a fixed smooth form has the
  integrated inner product of the velocity as its derivative.
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- **The inner product of the slices of two forms is jointly continuous.** For smooth forms `σ`
and `τ` on `N × M`, the pointwise inner product `⟨σ_p, τ_p⟩_y` of their slices
`σ_p = ι_p^* σ` and `τ_p = ι_p^* τ` is continuous in `(p, y)`. -/
theorem continuous_alternatingFormInner_mpullback_prodMk {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold J ∞ N] (σ τ : SmoothForm (J.prod I) (N × M) ℝ k) :
    Continuous fun p : N × M ↦ alternatingFormInner (TangentSpace I p.2) k
      ((mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) σ).val p.2)
      ((mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) τ).val p.2) := by
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact ((σ.contMDiff_mpullback_prodMk.of_le (m := 0) zero_le).alternatingFormInner_bundle
    (τ.contMDiff_mpullback_prodMk.of_le (m := 0) zero_le)).continuous

/-- The inner product of the slices of a smooth form on `N × M` with a fixed smooth form on `M` is
jointly continuous in the parameter and the point. -/
theorem continuous_alternatingFormInner_mpullback_prodMk_left {EN HN N : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
    (σ : SmoothForm (J.prod I) (N × M) ℝ k) (θ : SmoothForm I M ℝ k) :
    Continuous fun p : N × M ↦ alternatingFormInner (TangentSpace I p.2) k
      ((mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) σ).val p.2) (θ.val p.2) := by
  simpa only [mpullback_prodMk_mpullback_snd] using
    continuous_alternatingFormInner_mpullback_prodMk σ (mpullback Prod.snd contMDiff_snd θ)

variable [I.Boundaryless]

/-- **Differentiation of the integrated inner product of a family of forms.** For a smooth form `σ`
on `ℝ × M`, with slices `σ_t`, a smooth form `θ` on the compact manifold `M` and a finite measure
`μ`, the function `t ↦ ∫_M ⟨σ_t, θ⟩ dμ` has derivative `∫_M ⟨∂_t σ_t, θ⟩ dμ`, where `∂_t σ` is the
time derivative of `σ`. -/
theorem hasDerivAt_integral_alternatingFormInner_mpullback_prodMk [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ k) (θ : SmoothForm I M ℝ k) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ x, alternatingFormInner (TangentSpace I x) k
        ((mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ).val x) (θ.val x) ∂μ)
      (∫ x, alternatingFormInner (TangentSpace I x) k
        ((mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv).val x)
        (θ.val x) ∂μ) t := by
  have hG := continuous_alternatingFormInner_mpullback_prodMk_left σ θ
  have hG' := continuous_alternatingFormInner_mpullback_prodMk_left σ.timeDeriv θ
  -- The velocity pairing is bounded on the compact set `[t - 1, t + 1] × M`.
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod isCompact_univ).exists_bound_of_continuousOn
    hG'.continuousOn
  have hmeas (u : ℝ) : AEStronglyMeasurable (fun x : M ↦ alternatingFormInner (TangentSpace I x) k
      ((mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ).val x) (θ.val x)) μ :=
    (hG.comp (Continuous.prodMk_right u)).aestronglyMeasurable
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hG.comp (Continuous.prodMk_right t)).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (ball_mem_nhds t one_pos) (Filter.Eventually.of_forall hmeas)
    (Integrable.of_bound (hmeas t) C₀ (Filter.Eventually.of_forall fun x ↦ hC₀ x (mem_univ x)))
    (hG'.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x u hu ↦ hC (u, x) ⟨ball_subset_closedBall hu, mem_univ x⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun x u _ ↦ ?_)).2
  -- Pointwise, pairing with `θ x` is a linear functional on the finite-dimensional fibre, so it
  -- carries the velocity of the slices at `x` to the velocity of the pairing.
  have h := (LinearMap.toContinuousLinearMap
    ((alternatingFormInner (TangentSpace I x) k).flip (θ.val x))).hasFDerivAt.comp_hasDerivAt u
    (σ.hasDerivAt_mpullback_prodMk_timeDeriv u x)
  simpa [Function.comp_def] using h

end TauCeti.SmoothForm
