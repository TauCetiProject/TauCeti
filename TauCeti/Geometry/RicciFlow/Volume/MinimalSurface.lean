/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.MinimalSurface
public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.Volume.Immersion
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Immersion.TangentialTrace.Ricci

/-!
# Area decay of compact minimal surfaces under Ricci flow

At a time when a compact immersed surface is minimal in a three-dimensional Ricci flow,
its fixed-map area derivative is bounded above by minus half the intrinsic scalar integral
and minus half the ambient scalar lower bound times its area. This is the smooth immersion
part of the least-sphere area comparison.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.11 and Claim 18.12.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {f : M → N} {G : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {S : Set ℝ} {t : ℝ}

open Bundle.ContMDiffRiemannianMetric

namespace IsRicciFlowOn

variable (hf : ContMDiff I J ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
variable [CompactSpace M]

/-- At a minimal time slice the fixed-immersion area derivative is at most
minus half the total intrinsic scalar curvature, minus half an ambient scalar lower bound
times the area. For a sphere the total intrinsic scalar integral is given by Gauss–Bonnet. -/
theorem
  exists_hasDerivAt_riemannianTotalVolume_pullback_le_of_forall_immersionMeanCurvatureVector_eq_zero
    (hflow : IsRicciFlowOn G S) (ht : t ∈ interior S)
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 3)
    (hmin : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t).toRiemannianMetric⟩
      letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨((G t).pullback f (by simpa using hf) hinj).toRiemannianMetric⟩
      ∀ x, immersionMeanCurvatureVector (I := I) (leviCivitaConnection J N) f x = 0)
    {ρ : ℝ} (hρ : ∀ x, ρ ≤ (G t).scalarCurvature (f x)) :
    ∃ d : ℝ, HasDerivAt (fun τ ↦ riemannianTotalVolume I
      (WithMetric (((G τ).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj))) d t ∧
      d ≤ -(∫ x, ((G t).pullback f (by simpa using hf) hinj).scalarCurvature x.ofWithMetric
        ∂riemannianVolume I
          (WithMetric (((G t).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj))) / 2 -
        ρ / 2 * riemannianTotalVolume I
          (WithMetric (((G t).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj)) := by
  let m (τ : ℝ) := ((G τ).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj
  let μ := riemannianVolume I (WithMetric (m t))
  let m₀ := (G t).pullback f (by simpa using hf) hinj
  let trace (x : WithMetric (m t)) :=
    (G t).toRiemannianMetric.metricTracePullback f hinj (G t).ricciTensor x.ofWithMetric
  have htrace : Integrable trace μ :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_metricTracePullback_ricciTensor (hf.of_le (by simp)) hinj (G t)).comp
        WithMetric.continuous_ofWithMetric)
      (HasCompactSupport.of_compactSpace _)
  have hder := hasDerivAt_riemannianTotalVolume_pullback_of_ricciFlow
    (G := G) (hf.of_le (by simp)) hinj (t₀ := t)
    (fun x ↦ (hflow.isSmoothMetricFamilyOn.contMDiffAt
      (mem_interior_iff_mem_nhds.mp ht) (f x)).of_le (by simp))
    (fun x u v ↦ by simpa only [(G t).ricciTensor_def] using
      (hflow.isRicciFlowAt ht).hasDerivAt (f x) u v)
  refine ⟨-(∫ x, trace x ∂μ), ?_, ?_⟩
  · have hRic : (G t).ricciTensor =
        letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t).toRiemannianMetric⟩
        (leviCivitaConnection J N).ricciTensor := funext (G t).ricciTensor_def
    simpa only [m, μ, trace, hRic, integral_neg] using hder
  have hint : Integrable (fun x : WithMetric (m t) ↦ m₀.scalarCurvature x.ofWithMetric) μ :=
    Continuous.integrable_of_hasCompactSupport
      (m₀.continuous_scalarCurvature.comp WithMetric.continuous_ofWithMetric)
      (HasCompactSupport.of_compactSpace _)
  have htrace_bound :=
   add_div_two_le_metricTracePullback_ricciTensor_of_immersionMeanCurvatureVector_eq_zero
      (G t) hf hinj hE hF
  have hpoint (x : WithMetric (m t)) :
      ρ / 2 + m₀.scalarCurvature x.ofWithMetric / 2 ≤ trace x := by
    have h := htrace_bound x.ofWithMetric (hmin _)
    dsimp only [m₀, trace]
    linarith only [h, hρ x.ofWithMetric]
  have hbound : (∫ x, ρ / 2 + m₀.scalarCurvature x.ofWithMetric / 2 ∂μ) ≤ ∫ x, trace x ∂μ :=
    integral_mono ((integrable_const (ρ / 2)).add (hint.div_const 2)) htrace hpoint
  rw [integral_add (integrable_const _) (hint.div_const 2), integral_const, integral_div] at hbound
  rw [riemannianTotalVolume_def]
  simp only [μ, smul_eq_mul] at hbound
  linarith only [hbound]

end IsRicciFlowOn

end TauCeti
