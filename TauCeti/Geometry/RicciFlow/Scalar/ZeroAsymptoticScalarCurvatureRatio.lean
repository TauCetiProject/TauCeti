/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic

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
  have hlim : Tendsto (fun i ↦ Real.sqrt (Q i) * R) L (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using hQzero.sqrt.mul_const R
  filter_upwards [hlim.eventually_lt_const hb] with i hi s hs x hx
  have htime : t₀ + s / Q i ≤ t₀ :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
  refine (riemannCurvatureNorm_parabolicRescale_le_of_scalarCurvature_mul_sq_le
    (hQ i) hb hi.le (hR x) (hbound _ htime x) hx).trans_lt ?_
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
  have hmin : 0 < min ε (r⁻¹ ^ 2) := lt_min hε (by positivity)
  filter_upwards [
    eventually_riemannCurvatureNorm_parabolicRescale_lt_of_zero_asymptotic_scalar_curvature_ratio
      hQ hQzero hzero hbound hb hmin] with i hi
  dsimp only
  intro q hq
  let G := parabolicRescale g t₀ (hQ i)
  let D (x y : M) := riemannianEDist I (toWithMetric (G 0) x) (toWithMetric (G 0) y)
  let : EMetricSpace (WithMetric (G 0)) := .ofRiemannianMetric I _
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hmargin : b + ρ ≤ (D p q).toReal := hq
  have hpq : D p q ≠ ⊤ := by
    intro hpq
    rw [hpq, ENNReal.toReal_top] at hmargin
    linarith
  have hsep : ENNReal.ofReal b + ENNReal.ofReal ρ ≤ D p q := by
    rw [← ENNReal.ofReal_add hb.le hρ.le, ← ENNReal.ofReal_toReal hpq]
    exact ENNReal.ofReal_le_ofReal hmargin
  have hdisjoint : Disjoint
      (Metric.eball (toWithMetric (G 0) p) (ENNReal.ofReal b))
      (Metric.eball (toWithMetric (G 0) q) (ENNReal.ofReal ρ)) :=
    Metric.eball_disjoint hsep
  have hball (y : M) (hy : D q y < ENNReal.ofReal ρ) : b ≤ (D p y).toReal := by
    have hpy : ENNReal.ofReal b ≤ D p y :=
      le_of_not_gt fun h ↦ Set.disjoint_left.mp hdisjoint
        (Metric.mem_eball'.2 h) (Metric.mem_eball'.2 hy)
    have hfinite : D p y ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hpq, ne_top_of_lt hy⟩)
      (riemannianEDist_triangle (I := I) (x := toWithMetric (G 0) p)
        (y := toWithMetric (G 0) q) (z := toWithMetric (G 0) y))
    simpa only [ENNReal.toReal_ofReal hb.le] using ENNReal.toReal_mono hfinite hpy
  have hcurv (s : ℝ) (hs : s ≤ 0) (y : M) (hy : D q y < ENNReal.ofReal ρ) :=
    hi s hs y (hball y hy)
  refine ⟨fun s hs y hy ↦ (hcurv s hs y hy).trans_le (min_le_left _ _), ?_⟩
  have hκG : IsKappaNoncollapsedOn G (Iic 0) κ ⊤ := hκ.parabolicRescale_top (hQ i)
  exact (isKappaNoncollapsedOn_iff (Iic 0) κ ⊤).mp hκG 0 q r hr le_top
    (fun _ hs ↦ hs.2)
    ((parabolicCurvatureBound_iff (g := G) 0 q r).mpr fun s hs y hy ↦ by
      have hy' : D q y < ENNReal.ofReal r := by
        simpa only [D, riemannianEDist_comm (x := toWithMetric (G 0) q)] using hy
      exact (hcurv s hs.2 y (hy'.trans_le (ENNReal.ofReal_le_ofReal hrρ))).le.trans
        (min_le_right _ _))

end TauCeti.Manifold
