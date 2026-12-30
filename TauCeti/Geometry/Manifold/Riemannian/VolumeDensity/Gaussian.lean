/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module


public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls
import TauCeti.MeasureTheory.Integral.LayerCake.MetricGaussian.Normalization

/-!
# Small-time Gaussian mass for Riemannian volume

`Bundle.ContMDiffRiemannianMetric.gaussianMass` is the normalized Gaussian mass of a fixed
Riemannian metric with radius multiplier `b`. For a smooth metric on a smooth, preconnected,
boundaryless manifold of dimension `n`, if `b > 0` and the volume of every ball about the
center is at most `C * r ^ n` for a finite constant `C`, the mass tends to `b ^ n` as time
tends to zero from above. These integrals serve as comparison bounds for reduced volume.
-/

open Bundle Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M]

section

variable [IsManifold I 1 M] [T3Space M] [LindelofSpace M] {n : ℕ∞ω}

/-- Gaussian mass for a fixed metric, with radius `√(4τ) b` and normalization `(4πτ) ^ (-n/2)`. -/
public noncomputable def gaussianMass
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (p : M) (τ b : ℝ) : ℝ≥0∞ :=
  let : MetricSpace (WithMetric G) := TauCeti.MetricSpace.ofRiemannianMetric I _
  ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(finrank ℝ E : ℝ) / 2)) *
    ∫⁻ x : WithMetric G, ENNReal.ofReal (Real.exp (-((dist x (toWithMetric G p) /
      (Real.sqrt (4 * τ) * b)) ^ 2))) ∂riemannianVolume I (WithMetric G)

/-- The Gaussian mass is the normalized integral of the distance Gaussian. -/
public theorem gaussianMass_def
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (p : M) (τ b : ℝ) :
    let : MetricSpace (WithMetric G) := TauCeti.MetricSpace.ofRiemannianMetric I _
    G.gaussianMass p τ b =
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x : WithMetric G, ENNReal.ofReal (Real.exp (-((dist x (toWithMetric G p) /
          (Real.sqrt (4 * τ) * b)) ^ 2))) ∂riemannianVolume I (WithMetric G) :=
  (rfl)

end

variable [IsManifold I ∞ M] [I.Boundaryless] [T3Space M] [LindelofSpace M]

/-- For a smooth metric with a global volume power bound at the center and a positive radius
multiplier `b`, the Gaussian mass tends to `b` raised to the manifold dimension as time tends
to zero from above. -/
public theorem tendsto_gaussianMass
    (G : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (p : M) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : let : MetricSpace (WithMetric G) := TauCeti.MetricSpace.ofRiemannianMetric I _
      ∀ r > 0, riemannianVolume I (WithMetric G) (ball (toWithMetric G p) r) ≤
        C * ENNReal.ofReal r ^ finrank ℝ E) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun τ : ℝ ↦ G.gaussianMass p τ b) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal b ^ finrank ℝ E)) := by
  let : MetricSpace (WithMetric G) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let μ := riemannianVolume I (WithMetric G)
  simpa only [gaussianMass_def] using
    μ.tendsto_rpow_mul_lintegral_gaussian_dist (toWithMetric G p) _ hC hbound
      (TauCeti.Manifold.tendsto_riemannianVolume_ball_div_pow_nhdsGT_zero (I := I) _)
      (b := fun _ ↦ b) (Filter.Eventually.of_forall fun _ ↦ hb) tendsto_const_nhds

end Bundle.ContMDiffRiemannianMetric
