/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder.Basic
import TauCeti.Geometry.Manifold.Riemannian.Prod.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls

/-!
# All-scale noncollapse of the shrinking round cylinder

The shrinking round cylinder is uniformly noncollapsed at all scales before extinction:
some finite `κ > 0` works for every tested scale at every time `t < 1`, as proved in
`exists_pos_isKappaNoncollapsedOn_shrinkingCylinderMetric`. The full curvature norm bounds
the tested radius by the sphere-factor radius `√(2(n-1)(1-t))`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definitions 9.1–9.2 and
  Example 9.6 for the three-dimensional round cylinder.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Manifold MeasureTheory Metric Module Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "S" => sphere (0 : E) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)
local notation "roundMetric" =>
  ContMDiffRiemannianMetric.ofLE (sphereRoundMetric (E := E) (n := n)) (m := ∞) le_top

private theorem radius_le_sqrt_mul_of_curvature
    (hn : 2 ≤ n) {t r : ℝ} (ht : t < 1) (p : S × ℝ)
    (hc : Manifold.ParabolicCurvatureBound (shrinkingCylinderMetric (E := E) hn) t p r) :
    r ≤ Real.sqrt (2 * ((n : ℝ) - 1) * (1 - t)) := by
  have hK : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * 2) := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : 1 ≤ n - 1 := by omega
    have hm' : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    exact Real.one_le_sqrt.mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hm')])
  let a := 2 * ((n : ℝ) - 1) * (1 - t)
  have ha : 0 < a := two_mul_sub_one_mul_one_sub_pos hn ht
  have hradius := hc.radius_le_sqrt_div ha (zero_lt_one : (0 : ℝ) < 1) (by
    rw [riemannCurvatureNorm_shrinkingCylinderMetric hn ht]
    exact mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr ha.le))
  simpa only [div_one] using hradius

private theorem cylinder_testRadius_bounds {r R a : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hcurv : r ≤ Real.sqrt a) :
    let u := min (1 / 2) R * r
    u ≤ Real.sqrt a * R ∧ 2 * u ≤ r := by
  constructor
  · calc
      min (1 / 2) R * r ≤ R * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr
      _ ≤ Real.sqrt a * R := by
        rw [mul_comm R r]
        exact mul_le_mul_of_nonneg_right hcurv hR
  · have := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) R) hr
    linarith

/-- The shrinking round cylinder is uniformly noncollapsed at all scales before extinction. -/
theorem exists_pos_isKappaNoncollapsedOn_shrinkingCylinderMetric (hn : 2 ≤ n) :
    letI : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧ Manifold.IsKappaNoncollapsedOn
      (shrinkingCylinderMetric (E := E) hn) (Iio 1) κ ∞ := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  -- Choose a uniform small-ball bound for the unit sphere and a fixed radius fraction.
  let c : ℝ≥0 := 1 / 2
  have hc : c < 1 := by norm_num [c]
  obtain ⟨R, hR, hvol⟩ := (roundMetric).exists_pos_riemannianVolume_eball_lower_bound hc
  let δ := min (1 / 2 : ℝ) R
  have hδ : 0 < δ := lt_min (by norm_num) hR
  let C := (c : ℝ≥0∞) *
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hC : 0 < C := ENNReal.mul_pos (by norm_num [c])
    (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  have hδ' := (ENNReal.ofReal_pos.mpr hδ).ne'
  let κ := C * (2 * ENNReal.ofReal δ ^ (n + 1))
  have hκ : 0 < κ := ENNReal.mul_pos hC.ne' (mul_ne_zero (by norm_num) (pow_ne_zero _ hδ'))
  suffices hnc : Manifold.IsKappaNoncollapsedOn (shrinkingCylinderMetric (E := E) hn)
      (Iio 1) κ ∞ from
    ⟨min κ 1, lt_min hκ zero_lt_one, (min_le_right _ _).trans_lt ENNReal.one_lt_top,
      hnc.mono_kappa (min_le_left _ _)⟩
  rw [Manifold.isKappaNoncollapsedOn_iff]
  intro t p r hr _ htime hcurv
  have ht : t < 1 := htime ⟨sub_lt_self _ (sq_pos_of_pos hr), le_rfl⟩
  let a := 2 * ((n : ℝ) - 1) * (1 - t)
  have ha : 0 < a := two_mul_sub_one_mul_one_sub_pos hn ht
  let g := (roundMetric).rescale (fun _ ↦ a) contMDiff_const (fun _ ↦ ha)
  let u := δ * r
  -- The terminal curvature bound puts this fraction within the rescaled small-ball range.
  obtain ⟨hsmall, hur⟩ := cylinder_testRadius_bounds hr.le hR.le
    (radius_le_sqrt_mul_of_curvature hn ht p hcurv)
  have hprod := (roundMetric).le_riemannianVolume_riemannianEDist_lt_rescale_const_cylinder
    ha hvol p hsmall
  rw [finrank_euclideanSpace_fin] at hprod
  -- The type `WithMetric k` and its volume and distance depend on the supplied metric `k`.
  -- State the estimate as a predicate of the metric to transport all these dependencies at once.
  let VolumeBound (k : ContMDiffRiemannianMetric P ∞ (EuclideanSpace ℝ (Fin n) × ℝ)
      (TangentSpace P : S × ℝ → Type _)) : Prop :=
    C * (2 * ENNReal.ofReal δ ^ (n + 1)) * ENNReal.ofReal r ^ (n + 1) ≤
      riemannianVolume P (WithMetric k)
        {q | riemannianEDist P q (toWithMetric k p) < ENNReal.ofReal r}
  have hbound : VolumeBound g.cylinder := calc
    _ = (C * ENNReal.ofReal u ^ n) * ENNReal.ofReal (2 * u) := by
      rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul hδ.le, mul_pow, pow_succ (ENNReal.ofReal δ),
        pow_succ (ENNReal.ofReal r)]
      ring
    _ ≤ _ := hprod.trans
      (measure_mono fun _ h ↦ h.trans_le (ENNReal.ofReal_le_ofReal hur))
  -- The model has dimension `n + 1`, including its real-line factor.
  simp only [κ, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  exact (congrArg VolumeBound (shrinkingCylinderMetric_eq_rescale_cylinder hn ht)).mpr hbound

end TauCeti
