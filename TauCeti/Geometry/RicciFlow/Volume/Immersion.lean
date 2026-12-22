/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Immersion
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# Area variation of fixed immersions along Ricci flow

The derivative of the volume induced by a fixed compact immersion along Ricci flow
is minus the integral of the ambient Ricci tensor traced in its induced metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.11.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Function MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold I 2 M] [IsManifold J 1 N]
  {f : M → N} (hf : ContMDiff I J (1 + 1) f)
  (hinj : ∀ x, Injective (mfderiv I J f x)) {t₀ : ℝ}

variable [FiniteDimensional ℝ F] [T2Space N] [IsManifold J ∞ N] [CompactSpace M]
  {G : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}

/-- Along Ricci flow the volume of a fixed compact immersion has derivative equal to
the negative integral of the ambient Ricci tensor traced on the immersed tangent spaces. -/
theorem hasDerivAt_riemannianTotalVolume_pullback_of_ricciFlow
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) 1
      (fun p : ℝ × N ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
        p.2 ((G p.1).inner p.2)) (t₀, f x))
    (heq :
      letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t₀).toRiemannianMetric⟩
      ∀ x : M, ∀ v w, HasDerivAt (fun t ↦ (G t).inner (f x) v w)
        (-2 * (CovariantDerivative.leviCivitaConnection J N).ricciTensor (f x) v w) t₀) :
    HasDerivAt (fun t ↦ riemannianTotalVolume I
      (WithMetric (((G t).ofLE (m := 1) (by simp)).pullback f hf hinj)))
      (∫ x, -((G t₀).toRiemannianMetric.metricTracePullback f hinj
        (letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t₀).toRiemannianMetric⟩
         (CovariantDerivative.leviCivitaConnection J N).ricciTensor) x.ofWithMetric)
        ∂riemannianVolume I
          (WithMetric (((G t₀).ofLE (m := 1) (by simp)).pullback f hf hinj))) t₀ := by
  let _ : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t₀).toRiemannianMetric⟩
  let g₁ (t : ℝ) := (G t).ofLE (m := 1) (by simp)
  let Ric := (CovariantDerivative.leviCivitaConnection J N).ricciTensor
  have hD := hasDerivAt_riemannianTotalVolume_pullback_metric (g := g₁) hf hinj
    (fun x ↦ by simpa only [g₁, ofLE_inner] using hg x)
    (fun y ↦ (-2 : ℝ) • Ric y) (fun x v w ↦ by
      simpa only [g₁, ofLE_inner, LinearMap.smul_apply, smul_eq_mul] using heq x v w)
  convert hD using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    dsimp only [g₁, Ric]
    rw [RiemannianMetric.metricTracePullback_smul, toRiemannianMetric_ofLE]
    ring


end Bundle.ContMDiffRiemannianMetric
