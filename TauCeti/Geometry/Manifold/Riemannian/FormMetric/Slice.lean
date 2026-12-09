/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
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
Riemannian volume as `μ` this is the derivative of the `L²` pairing of the slices with `θ`, through
which the harmonic projections of the slices are compared with those of the velocities.

## Main results

* `TauCeti.SmoothForm.continuous_alternatingFormInner_mpullback_prodMk`: the inner product of the
  slices of two smooth forms on `N × M` is jointly continuous.
* `TauCeti.SmoothForm.hasDerivAt_integral_alternatingFormInner_mpullback_prodMk`: the integrated
  inner product of the slices of a smooth form on `ℝ × M` with a fixed smooth form has the
  integrated inner product of the velocity as its derivative.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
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
  -- `ContMDiff.alternatingFormInner_bundle` is applied at `n = 0`, so it needs a `C⁰` Riemannian
  -- bundle; a continuous metric is one, but by a theorem rather than an instance.
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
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
  -- The slices and velocities pair continuously with `θ` on the compact `M`, so the integral can be
  -- differentiated under the integral sign with the whole of `M` as the fixed compact support.
  -- Unifying the integrands with the goal is higher-order, so the derivative family `D₁` is named
  -- and the result is elaborated first and then checked against the goal by `(· :)`.
  refine (hasDerivAt_integral_of_compact_support (μ := μ) (t₀ := t) (U := univ) (K := univ)
    Filter.univ_mem isCompact_univ
    (fun u _ ↦ (continuous_alternatingFormInner_mpullback_prodMk_left σ θ).comp
      (Continuous.prodMk_right u))
    (D₁ := fun u x ↦ alternatingFormInner (TangentSpace I x) k
        ((mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv).val x) (θ.val x))
    (continuous_alternatingFormInner_mpullback_prodMk_left σ.timeDeriv θ).continuousOn
    (fun u _ x ↦ ?_) (by simp) :)
  -- Pointwise, pairing with `θ x` is a linear functional on the finite-dimensional fibre, so it
  -- carries the velocity of the slices at `x` to the velocity of the pairing.
  have h := (LinearMap.toContinuousLinearMap
    ((alternatingFormInner (TangentSpace I x) k).flip (θ.val x))).hasFDerivAt.comp_hasDerivAt u
    (σ.hasDerivAt_mpullback_prodMk_timeDeriv u x)
  simpa [Function.comp_def] using h

end TauCeti.SmoothForm
