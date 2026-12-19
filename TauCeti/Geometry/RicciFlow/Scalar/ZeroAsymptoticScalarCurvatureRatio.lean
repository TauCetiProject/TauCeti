/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Scalar.QuadraticScalarCurvatureDecay

/-!
# Curvature and volume at zero asymptotic scalar curvature ratio

As the positive parabolic rescaling factors tend to zero, the full curvature norm
tends uniformly to zero at finite rescaled terminal distance at least `b > 0`.
This uses zero terminal asymptotic scalar curvature ratio and domination of the
past curvature norm by terminal scalar curvature.

At centers whose finite terminal distance is at least `b + ρ`, the curvature
estimate holds on the ball of radius `ρ`. All-scale noncollapse then gives a
uniform lower volume bound on the ball of radius `0 < r ≤ ρ`. These are inputs
for uniform normal charts in the exterior blow-down.

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2, Case 2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {t₀ : ℝ} {p : M}

/-- As positive rescaling factors tend to zero, zero terminal asymptotic scalar curvature ratio
gives uniform decay of the full curvature norm at finite rescaled terminal distance at least
`b > 0`. The norm bound by the terminal scalar curvature supplies control over the past. -/
theorem
    eventually_riemannCurvatureNorm_parabolicRescale_lt_of_zero_asymptotic_scalar_curvature_ratio
    {L : Filter ι} {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q L (𝓝 0))
    (hzero : ∀ C > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤
      (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal →
      (g t₀).scalarCurvature x *
        (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal ^ 2 ≤ C)
    (hbound : ∀ t ≤ t₀, ∀ x, (g t).riemannCurvatureNorm x ≤ (g t₀).scalarCurvature x)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ s ≤ 0, ∀ x : M,
      b ≤ (riemannianEDist I (toWithMetric (parabolicRescale g t₀ (hQ i) 0) p)
        (toWithMetric (parabolicRescale g t₀ (hQ i) 0) x)).toReal →
      (parabolicRescale g t₀ (hQ i) s).riemannCurvatureNorm x < ε := by
  let C := (ε / 2) * b ^ 2
  have hC : 0 < C := mul_pos (half_pos hε) (sq_pos_of_pos hb)
  obtain ⟨R, hR⟩ := hzero C hC
  filter_upwards [eventually_riemannCurvatureNorm_parabolicRescale_le_of_quadratic_decay
    hQ hQzero hb hR hbound] with i hi s hs x hx
  refine (hi s hs x hx).trans_lt ?_
  simpa only [C, mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')] using half_lt_self hε

variable [T3Space M] [LindelofSpace M]

/-- For centers at finite terminal distance at least `b + ρ`, curvature is eventually small
on the ball of radius `ρ` throughout the rescaled past. The ball of radius `r ≤ ρ` has a lower
volume bound with the original all-scale noncollapse constant. These estimates supply the
curvature and volume inputs for uniform normal charts in the exterior blow-down. -/
theorem eventually_exterior_curvature_and_volume_bounds_of_zero_asymptotic_scalar_curvature_ratio
    {L : Filter ι} {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q L (𝓝 0))
    (hzero : ∀ C > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤
      (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal →
      (g t₀).scalarCurvature x *
        (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal ^ 2 ≤ C)
    (hbound : ∀ t ≤ t₀, ∀ x, (g t).riemannCurvatureNorm x ≤ (g t₀).scalarCurvature x)
    {κ : ℝ≥0∞} (hκ : IsKappaNoncollapsedOn g (Iic t₀) κ ⊤)
    {b r ρ ε : ℝ} (hb : 0 < b) (hr : 0 < r) (hrρ : r ≤ ρ) (hε : 0 < ε) :
    ∀ᶠ i in L,
      let G := parabolicRescale g t₀ (hQ i)
      letI : EMetricSpace (WithMetric (G 0)) := .ofRiemannianMetric I _
      ∀ q : M, b + ρ ≤
        (riemannianEDist I (toWithMetric (G 0) p) (toWithMetric (G 0) q)).toReal →
        (∀ s ≤ 0, ∀ y : M,
          riemannianEDist I (toWithMetric (G 0) q) (toWithMetric (G 0) y) < ENNReal.ofReal ρ →
          (G s).riemannCurvatureNorm y < ε) ∧
        κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolume I _ (Metric.eball (toWithMetric (G 0) q) (ENNReal.ofReal r)) := by
  let δ := min (ε / 2) (r⁻¹ ^ 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by positivity)
  obtain ⟨R, hR⟩ := hzero (δ * b ^ 2) (mul_pos hδ (sq_pos_of_pos hb))
  filter_upwards [eventually_exterior_curvature_and_volume_bounds_of_quadratic_decay
    hQ hQzero hR hbound hκ hb (hr.trans_le hrρ)] with i hi
  dsimp only
  intro q hq
  have hδeq : δ * b ^ 2 / b ^ 2 = δ := mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')
  obtain ⟨hc, hv⟩ := hi q hq
  exact ⟨fun s hs y hy ↦ ((hc s hs y hy).trans_eq hδeq).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε)),
    hv r hr hrρ (hδeq.trans_le (min_le_right _ _))⟩

end TauCeti.Manifold
