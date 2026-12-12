/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Bounds
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic

/-!
# Curvature and volume on rescaled exterior balls at zero scalar ratio

Quadratic scalar decay at a terminal time gives a uniform bound on full curvature
outside any fixed positive radius in the terminal metric of a shrinking parabolic
rescaling. Pointwise scalar monotonicity and curvature-operator nonnegativity
extend this bound throughout the rescaled past. At centers separated from the
vertex, all-scale noncollapse gives a uniform lower volume bound on terminal
balls of fixed radius.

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

/-- A quadratic terminal scalar bound controls the rescaled exterior curvature norm
at any time when the original curvature norm is bounded by the terminal scalar value. -/
theorem riemannCurvatureNorm_parabolicRescale_le_of_quadratic_scalar_decay
    {Q b C R s : ℝ} {x : M} (hQ : 0 < Q) (hb : 0 < b)
    (hscale : Real.sqrt Q * R ≤ b)
    (hdecay : R ≤
      (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal →
      (g t₀).scalarCurvature x *
        (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal ^ 2 ≤ C)
    (hbound : (g (t₀ + s / Q)).riemannCurvatureNorm x ≤ (g t₀).scalarCurvature x)
    (hx : b ≤ (riemannianEDist I (toWithMetric (parabolicRescale g t₀ hQ 0) p)
      (toWithMetric (parabolicRescale g t₀ hQ 0) x)).toReal) :
    (parabolicRescale g t₀ hQ s).riemannCurvatureNorm x ≤ C / b ^ 2 := by
  let d := (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal
  have hsqrt := Real.sqrt_pos.mpr hQ
  have hbd : b ≤ Real.sqrt Q * d := by
    simpa only [riemannianEDist_parabolicRescale_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hsqrt.le, d] using hx
  have hRd : R ≤ d := le_of_mul_le_mul_left (hscale.trans hbd) hsqrt
  have hb2 : b ^ 2 ≤ Q * d ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hQ.le] using pow_le_pow_left₀ hb.le hbd 2
  have hmul : (Q⁻¹ * (g t₀).scalarCurvature x) * b ^ 2 ≤ C := by
    have hscal : 0 ≤ (g t₀).scalarCurvature x :=
      ((g (t₀ + s / Q)).riemannCurvatureNorm_nonneg x).trans hbound
    calc
      _ ≤ (Q⁻¹ * (g t₀).scalarCurvature x) * (Q * d ^ 2) :=
        mul_le_mul_of_nonneg_left hb2 (mul_nonneg (inv_nonneg.mpr hQ.le) hscal)
      _ = (g t₀).scalarCurvature x * d ^ 2 := by field_simp
      _ ≤ C := hdecay hRd
  rw [parabolicRescale_def, ContMDiffRiemannianMetric.riemannCurvatureNorm_rescale_const _ hQ]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hQ.le)).trans
    ((le_div_iff₀ (sq_pos_of_pos hb)).2 hmul)

/-- Zero quadratic scalar ratio gives uniform decay of the full rescaled curvature
outside any fixed positive terminal radius, over the whole rescaled past. -/
theorem eventually_riemannCurvatureNorm_parabolicRescale_lt_of_zero_scalar_ratio
    {L : Filter ι} {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q L (𝓝 0))
    (hzero : ∀ C > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤
      (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal →
      (g t₀).scalarCurvature x *
        (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal ^ 2 ≤ C)
    (hpos : ∀ t ≤ t₀, ∀ x, (g t).HasNonnegativeCurvatureOperatorAt x)
    (hmono : ∀ t ≤ t₀, ∀ x, (g t).scalarCurvature x ≤ (g t₀).scalarCurvature x)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ s ≤ 0, ∀ x : M,
      b ≤ (riemannianEDist I (toWithMetric (parabolicRescale g t₀ (hQ i) 0) p)
        (toWithMetric (parabolicRescale g t₀ (hQ i) 0) x)).toReal →
      (parabolicRescale g t₀ (hQ i) s).riemannCurvatureNorm x < ε := by
  let C := (ε / 2) * b ^ 2
  have hC : 0 < C := mul_pos (half_pos hε) (sq_pos_of_pos hb)
  obtain ⟨R, hR⟩ := hzero C hC
  have hlim : Tendsto (fun i ↦ Real.sqrt (Q i) * R) L (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hQzero).mul_const R
  filter_upwards [hlim.eventually_lt_const hb] with i hi s hs x hx
  have htime : t₀ + s / Q i ≤ t₀ :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
  have hbound := ((g _).riemannCurvatureNorm_le_scalarCurvature x (hpos _ htime x)).trans
    (hmono _ htime x)
  refine (riemannCurvatureNorm_parabolicRescale_le_of_quadratic_scalar_decay
    (hQ i) hb hi.le (hR x) hbound hx).trans_lt ?_
  simpa only [C, mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')] using half_lt_self hε

variable [T3Space M] [LindelofSpace M] [PreconnectedSpace M]

/-- Exterior terminal balls of fixed radius eventually satisfy the volume lower bound with
the original all-scale noncollapse constant. On the twice-radius balls, curvature is
uniformly small throughout the rescaled past, simultaneously for all indicated centers. -/
theorem eventually_parabolicRescale_exterior_ball_bounds_of_zero_scalar_ratio
    {L : Filter ι} {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q L (𝓝 0))
    (hzero : ∀ C > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤
      (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal →
      (g t₀).scalarCurvature x *
        (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal ^ 2 ≤ C)
    (hpos : ∀ t ≤ t₀, ∀ x, (g t).HasNonnegativeCurvatureOperatorAt x)
    (hmono : ∀ t ≤ t₀, ∀ x, (g t).scalarCurvature x ≤ (g t₀).scalarCurvature x)
    {κ : ℝ≥0∞} (hκ : IsKappaNoncollapsedOn g (Iic t₀) κ ⊤)
    {b r ε : ℝ} (hb : 0 < b) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ i in L,
      let G := parabolicRescale g t₀ (hQ i)
      letI : EMetricSpace (WithMetric (G 0)) := .ofRiemannianMetric I _
      ∀ q : M, b + 2 * r ≤
        (riemannianEDist I (toWithMetric (G 0) p) (toWithMetric (G 0) q)).toReal →
        (∀ s ≤ 0, ∀ y : M,
          riemannianEDist I (toWithMetric (G 0) q) (toWithMetric (G 0) y) < ENNReal.ofReal (2 * r) →
          (G s).riemannCurvatureNorm y < ε) ∧
        κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolume I _ (Metric.eball (toWithMetric (G 0) q) (ENNReal.ofReal r)) := by
  have hmin : 0 < min ε (r⁻¹ ^ 2) := lt_min hε (by positivity)
  filter_upwards [eventually_riemannCurvatureNorm_parabolicRescale_lt_of_zero_scalar_ratio
    hQ hQzero hzero hpos hmono hb hmin] with i hi
  dsimp only
  intro q hq
  let G := parabolicRescale g t₀ (hQ i)
  let D (x y : M) := riemannianEDist I (toWithMetric (G 0) x) (toWithMetric (G 0) y)
  have hfinite (x y : M) : D x y ≠ ⊤ := riemannianEDist_ne_top I _ _
  have hball (y : M) (hy : D q y < ENNReal.ofReal (2 * r)) : b ≤ (D p y).toReal := by
    have htri : (D p q).toReal ≤ (D p y).toReal + (D q y).toReal := by
      rw [← ENNReal.toReal_add (hfinite p y) (hfinite q y)]
      apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinite p y, hfinite q y⟩)
      simpa only [D, riemannianEDist_comm (x := toWithMetric (G 0) q)] using
        (riemannianEDist_triangle (I := I) (x := toWithMetric (G 0) p)
          (y := toWithMetric (G 0) y) (z := toWithMetric (G 0) q))
    linarith [ENNReal.toReal_lt_of_lt_ofReal hy]
  have hcurv (s : ℝ) (hs : s ≤ 0) (y : M) (hy : D q y < ENNReal.ofReal (2 * r)) :=
    hi s hs y (hball y hy)
  refine ⟨fun s hs y hy ↦ (hcurv s hs y hy).trans_le (min_le_left _ _), ?_⟩
  have hκG : IsKappaNoncollapsedOn G (Iic 0) κ ⊤ := by
    simpa only [ENNReal.mul_top
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr (hQ i)))] using
        hκ.parabolicRescale (hQ i)
  exact (isKappaNoncollapsedOn_iff (Iic 0) κ ⊤).mp hκG 0 q r hr le_top
    (fun _ hs ↦ hs.2)
    ((parabolicCurvatureBound_iff (g := G) 0 q r).mpr fun s hs y hy ↦ by
      have hy' : D q y < ENNReal.ofReal r := by
        -- Unfold the terminal distance to use symmetry with the cylinder's argument order.
        change riemannianEDist I (toWithMetric (G 0) q) (toWithMetric (G 0) y) < _
        rwa [riemannianEDist_comm]
      have hrr : ENNReal.ofReal r ≤ ENNReal.ofReal (2 * r) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      exact (hcurv s hs.2 y (hy'.trans_le hrr)).le.trans (min_le_right _ _))

end TauCeti.Manifold
