/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Bounds
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curvature.PointPicking

/-!
# Curvature selection for backward parabolic rescaling

Maximizing the square root of terminal scalar curvature times the distance to
the edge of a search ball gives a center with positive curvature and a
curvature-controlled neighborhood. Scalar monotonicity transports this
control backward in time. With nonnegative curvature operator, it also bounds
the full curvature norm throughout the resulting cylinder.

The rescaling normalizes scalar curvature at the selected center and preserves
the noncollapse constant. The radius on which the normalized curvature is
controlled grows with the initial radius times the square root of the initial
scalar curvature. The curvature bound gives a lower volume bound for balls
within this radius at scales small enough for the noncollapse test.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 9.62
  and Lemma 9.65.
* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M]

variable {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- Scalar normalization at a center picked on the terminal slice. On the ball of rescaled
radius `L`, scalar curvature is at most four throughout the past and the full curvature norm
is at most `2 * n²`, where `n` is the model dimension. The hypotheses are only needed on the
original search ball. -/
theorem exists_parabolicRescale_scalarCurvature_eq_one_le
    [PreconnectedSpace M] (b : ℝ) (x : M) {r : ℝ} (hr : 0 < r)
    (hx : 0 < (g b).scalarCurvature x)
    (hcompact : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g b))
      IsCompact (Metric.closedBall (toWithMetric (g b) x) r))
    (hmono : ∀ s ≤ b, ∀ y : M,
      riemannianEDist I (toWithMetric (g b) y) (toWithMetric (g b) x) < ENNReal.ofReal r →
        (g s).scalarCurvature y ≤ (g b).scalarCurvature y)
    (hpos : ∀ s ≤ b, ∀ y : M,
      riemannianEDist I (toWithMetric (g b) y) (toWithMetric (g b) x) < ENNReal.ofReal r →
        (g s).HasNonnegativeCurvatureOperatorAt y) :
    ∃ (q : M) (Q : ℝ) (hQ : 0 < Q) (L : ℝ),
      let G := parabolicRescale g b hQ
      riemannianEDist I (toWithMetric (g b) q) (toWithMetric (g b) x) < ENNReal.ofReal r ∧
      Q = (g b).scalarCurvature q ∧ (g b).scalarCurvature x ≤ Q ∧
      r * Real.sqrt ((g b).scalarCurvature x) / 2 ≤ L ∧
      (G 0).scalarCurvature q = 1 ∧
      ∀ s ≤ 0, ∀ y : M,
        riemannianEDist I (toWithMetric (G 0) y) (toWithMetric (G 0) q) < ENNReal.ofReal L →
        (G s).scalarCurvature y ≤ 4 ∧
        (G s).riemannCurvatureNorm y ≤ 2 * (Module.finrank ℝ E : ℝ) ^ 2 := by
  obtain ⟨q, ρ, hq, hqx, _, hL, hcontrol⟩ :=
    (g b).exists_scalarCurvature_pointPicking x hr hx hcompact
  let Q := (g b).scalarCurvature q
  have hQ : 0 < Q := hx.trans_le hqx
  let c := Real.sqrt Q
  have hc : 0 < c := Real.sqrt_pos.mpr hQ
  have hnormal : (parabolicRescale g b hQ 0).scalarCurvature q = 1 := by
    rw [scalarCurvature_parabolicRescale, zero_div, add_zero, inv_mul_cancel₀ hQ.ne']
  refine ⟨q, Q, hQ, ρ * c, hq, rfl, hqx, hL, hnormal, ?_⟩
  intro s hs y hy
  have hball :
      riemannianEDist I (toWithMetric (g b) y) (toWithMetric (g b) q) < ENNReal.ofReal ρ := by
    rw [riemannianEDist_parabolicRescale_zero,
      mul_comm ρ c, ENNReal.ofReal_mul hc.le,
      ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top] at hy
    exact hy
  obtain ⟨hyx, hyq⟩ := hcontrol y hball
  have htime : b + s / Q ≤ b :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
  have hscal := (hmono _ htime y hyx).trans hyq
  have hnorm := (g (b + s / Q)).riemannCurvatureNorm_le_finrank_sq_mul_div_two_of_scalarCurvature_le
    y (hpos _ htime y hyx) hscal
  constructor
  · rw [scalarCurvature_parabolicRescale, ← div_eq_inv_mul, div_le_iff₀ hQ]
    exact hscal
  · rw [parabolicRescale_def, ContMDiffRiemannianMetric.riemannCurvatureNorm_rescale_const _ hQ,
      ← div_eq_inv_mul, div_le_iff₀ hQ]
    convert hnorm using 1
    ring

/-- Scalar normalization at a selected center preserves all-scale noncollapse and bounds the
volume from below on the terminal ball at every radius within the controlled region whose
inverse square bounds the full curvature norm there. -/
theorem IsKappaNoncollapsedOn.exists_parabolicRescale_scalarCurvature_eq_one_le_riemannianVolume
    [PreconnectedSpace M] [LindelofSpace M] {κ : ℝ≥0∞} {b : ℝ}
    (hg : IsKappaNoncollapsedOn g (Iic b) κ ∞) (x : M) {r : ℝ} (hr : 0 < r)
    (hx : 0 < (g b).scalarCurvature x)
    (hcompact : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g b))
      IsCompact (Metric.closedBall (toWithMetric (g b) x) r))
    (hmono : ∀ s ≤ b, ∀ y : M,
      riemannianEDist I (toWithMetric (g b) y) (toWithMetric (g b) x) < ENNReal.ofReal r →
        (g s).scalarCurvature y ≤ (g b).scalarCurvature y)
    (hpos : ∀ s ≤ b, ∀ y : M,
      riemannianEDist I (toWithMetric (g b) y) (toWithMetric (g b) x) < ENNReal.ofReal r →
        (g s).HasNonnegativeCurvatureOperatorAt y) :
    ∃ (q : M) (Q : ℝ) (hQ : 0 < Q) (L : ℝ),
      let G := TauCeti.Manifold.parabolicRescale g b hQ
      riemannianEDist I (toWithMetric (g b) q) (toWithMetric (g b) x) < ENNReal.ofReal r ∧
      Q = (g b).scalarCurvature q ∧ (g b).scalarCurvature x ≤ Q ∧
      r * Real.sqrt ((g b).scalarCurvature x) / 2 ≤ L ∧
      (G 0).scalarCurvature q = 1 ∧
      (∀ s ≤ 0, ∀ y : M,
        riemannianEDist I (toWithMetric (G 0) y) (toWithMetric (G 0) q) < ENNReal.ofReal L →
        (G s).scalarCurvature y ≤ 4 ∧
        (G s).riemannCurvatureNorm y ≤ 2 * (Module.finrank ℝ E : ℝ) ^ 2) ∧
      IsKappaNoncollapsedOn G (Iic 0) κ ∞ ∧
      ∀ a : ℝ, 0 < a → a ≤ L → 2 * (Module.finrank ℝ E : ℝ) ^ 2 ≤ a⁻¹ ^ 2 →
        letI : EMetricSpace (WithMetric (G 0)) := .ofRiemannianMetric I _
        κ * ENNReal.ofReal a ^ Module.finrank ℝ E ≤
          riemannianVolume I _ (Metric.eball (toWithMetric (G 0) q) (ENNReal.ofReal a)) := by
  obtain ⟨q, Q, hQ, L, hq, hQeq, hqx, hL, hnormal, hcurv⟩ :=
    exists_parabolicRescale_scalarCurvature_eq_one_le b x hr hx hcompact hmono hpos
  let G := TauCeti.Manifold.parabolicRescale g b hQ
  have hG : IsKappaNoncollapsedOn G (Iic 0) κ ∞ := by
    simpa only [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr hQ))]
      using hg.parabolicRescale hQ
  refine ⟨q, Q, hQ, L, hq, hQeq, hqx, hL, hnormal, hcurv, hG, ?_⟩
  intro a ha haL hnorm
  apply (isKappaNoncollapsedOn_iff (g := G) _ _ _).mp hG 0 q a ha le_top (fun _ hs ↦ hs.2)
  rw [parabolicCurvatureBound_iff]
  intro s hs y hy
  exact (hcurv s hs.2 y (hy.trans_le (ENNReal.ofReal_le_ofReal haL))).2.trans hnorm

end TauCeti.Manifold
