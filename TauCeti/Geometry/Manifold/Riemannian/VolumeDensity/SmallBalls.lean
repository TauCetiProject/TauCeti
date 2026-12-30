/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Euclidean.Volume.UnitBall.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Data.ENNReal.Mul
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.NormDet
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normal
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume bounds for Riemannian balls

At a fixed centre, the volume of a sufficiently small geodesic ball lies between any
two strict multiplicative margins around the Euclidean volume of the same radius.
Consequently, dividing the volume by the radius to the power of the dimension gives a
quantity tending to the Euclidean unit ball volume as the radius decreases to zero.

On a smooth Riemannian manifold, sufficiently small metric balls have volume at least any
fixed fraction less than one of the Euclidean ball volume. The radius can be chosen uniformly
on an open neighbourhood of any compact set of centres. No completeness or curvature bound
is required, and the result includes dimension zero and the empty compact set.

On a compact manifold, a smaller positive volume ratio gives a uniform lower bound for
all positive radii up to any prescribed finite bound. On a closed Riemannian manifold, in
particular, the closed balls of small radius `r` have volume at least a constant times `r ^ n`,
uniformly in the centre
(`TauCeti.Manifold.exists_pos_mul_rpow_le_riemannianVolume_real_closedBall`).

The proof uses one normal chart near each centre, continuity of its Riemannian Jacobian at
the origin, and the change-of-variables formula for the native Riemannian volume. Coordinate
balls about nearby centres give the local uniform estimate; a finite cover gives a common
radius. In dimension three the coefficient `1 / 2` is the volume condition used when choosing
a normalized initial metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 4.10.
* Public formalizations:
  [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
  and [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology NNReal

noncomputable section

namespace TauCeti.Manifold

section ExponentialJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Near zero, the Jacobian of the exponential map in an orthonormal tangent basis is between
any two strict margins around one. -/
theorem eventually_riemannianJacobian_riemannianExp_bounds (p : M)
    (A : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p))
    {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    ∀ᶠ v in 𝓝 (0 : TangentSpace I p),
      a < riemannianJacobian (I := I) A.toBasis (riemannianExp I M p) v ∧
      riemannianJacobian (I := I) A.toBasis (riemannianExp I M p) v < b := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hJ0 : riemannianJacobian (I := I) A.toBasis (riemannianExp I M p) 0 = 1 := by
    rw [riemannianJacobian_eq_normDet, normDet_mfderiv_riemannianExp_zero]
  have hcont := (continuousOn_riemannianJacobian (I := I) A.toBasis
    ((contMDiffOn_riemannianExp (I := I) (M := M) p).of_le (by simp))
    (isOpen_expDomain p)).continuousAt ((isOpen_expDomain p).mem_nhds (zero_mem_expDomain p))
  exact (hcont.eventually_const_lt (hJ0 ▸ ha)).and (hcont.eventually_lt_const (hJ0 ▸ hb))

end ExponentialJacobian

section FixedCentre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Smoothness supplies the Riemannian bundle continuity used to define the volume. -/
local instance instIsContinuousRiemannianBundleFixedCentre :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- For each fixed centre, the volume of a sufficiently small geodesic ball is bounded above and
below by any strict multiplicative margins around the Euclidean volume. -/
theorem eventually_riemannianVolume_ball_bounds (p : M) {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal a * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r) ≤
        riemannianVolume I M (Metric.ball p r) ∧
      riemannianVolume I M (Metric.ball p r) ≤
        ENNReal.ofReal b *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r) := by
  obtain ⟨R, hR, hnormal⟩ := exists_isNormalDomain_ball (I := I) p
  let A := (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex
    (finCongr (finrank_tangentSpace (I := I) p))
  let e := A.repr.symm
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_riemannianJacobian_riemannianExp_bounds p A ha hb)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min R δ :=
    (gt_mem_nhds (lt_min hR hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall] with r hr
  have hrR : Metric.ball (0 : TangentSpace I p) r ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (hr.trans_le (min_le_left R δ)).le
  have hrδ : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r ⊆ Metric.ball 0 δ :=
    Metric.ball_subset_ball (hr.trans_le (min_le_right R δ)).le
  have hs : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r) :=
    Metric.isOpen_ball.measurableSet
  have hcov := hnormal.riemannianVolume_ball_eq_setLIntegral_normDet e hrR
  simp_rw [← riemannianJacobian_eq_normDet (I := I) A] at hcov
  have hJ x (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r) := by
    have hdist : dist (e x) (0 : TangentSpace I p) = dist x 0 := by
      simpa only [map_zero] using e.isometry.dist_eq x 0
    exact hδbound (e x) (by simpa only [Metric.mem_ball, hdist] using hrδ hx)
  rw [hcov]
  constructor
  · simpa only [lintegral_const, Measure.restrict_apply_univ] using
      (setLIntegral_mono' (μ := volume) hs
        (fun x hx ↦ ENNReal.ofReal_le_ofReal (hJ x hx).1.le))
  · simpa only [lintegral_const, Measure.restrict_apply_univ] using
      (setLIntegral_mono' (μ := volume) hs
        (fun x hx ↦ ENNReal.ofReal_le_ofReal (hJ x hx).2.le))

/-- In dimension two, the volume bounds for small balls use the Euclidean area `π r²`. -/
theorem eventually_riemannianVolume_ball_toReal_bounds_of_finrank_eq_two (p : M)
    (hdim : Module.finrank ℝ E = 2) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      b⁻¹ * (r ^ 2 * Real.pi) ≤ (riemannianVolume I M (Metric.ball p r)).toReal ∧
      (riemannianVolume I M (Metric.ball p r)).toReal ≤ b * (r ^ 2 * Real.pi) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have h := eventually_riemannianVolume_ball_bounds (I := I) p ((inv_lt_one₀ hb0).2 hb) hb
  rw [hdim] at h
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
  have hupper : ENNReal.ofReal b * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    finiteness
  have hfinite : riemannianVolume I M (Metric.ball p r) ≠ ⊤ := (hr.2.trans_lt hupper.lt_top).ne
  have hlow := ENNReal.toReal_mono hfinite hr.1
  have hhigh := ENNReal.toReal_mono hupper hr.2
  simpa only [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hb0.le), ENNReal.toReal_ofReal hb0.le,
    ENNReal.toReal_ofReal (le_of_lt hr0), ENNReal.toReal_ofReal Real.pi_pos.le] using
    And.intro hlow hhigh

open Metric

/-- Every coefficient strictly below the Euclidean unit-ball volume gives a strict lower bound
for the volume of all sufficiently small positive-radius balls about `p`. -/
theorem eventually_mul_pow_lt_riemannianVolume_ball (p : M) {c : ℝ≥0∞}
    (hc : c < unitBallVolume (Module.finrank ℝ E)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      c * ENNReal.ofReal s ^ Module.finrank ℝ E < riemannianVolume I M (ball p s) := by
  let eucl := unitBallVolume (Module.finrank ℝ E)
  have hsep : c * 1 < 1 * eucl := by simpa only [one_mul, mul_one] using hc
  obtain ⟨a, hcoeff, ha⟩ := ENNReal.exists_rat_mul_lt_of_mul_lt_mul
    (hc.trans_le le_top).ne ENNReal.one_ne_top hsep
  have ha' : (a : ℝ) < 1 := ENNReal.ofReal_lt_one.mp (by simpa only [mul_one] using ha)
  filter_upwards [self_mem_nhdsWithin, eventually_riemannianVolume_ball_bounds
    (I := I) p ha' (by norm_num : (1 : ℝ) < 2)] with s hs hb
  rw [volume_ball_eq_unitBallVolume_mul _ hs, finrank_euclideanSpace_fin, ← mul_assoc] at hb
  exact (ENNReal.mul_lt_mul_left (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hcoeff).trans_le hb.1

/-- At a fixed center the quotient of ball volume by radius to the dimension
tends to the Euclidean unit-ball volume as the positive radius tends to zero. -/
theorem tendsto_riemannianVolume_ball_div_pow_nhdsGT_zero (p : M) :
    Tendsto (fun r : ℝ ↦ riemannianVolume I M (ball p r) /
      ENNReal.ofReal r ^ Module.finrank ℝ E) (𝓝[>] 0)
      (𝓝 (unitBallVolume (Module.finrank ℝ E))) := by
  let n := Module.finrank ℝ E
  let eucl := unitBallVolume n
  have hω₀ : eucl ≠ 0 := unitBallVolume_ne_zero _
  have hωt : eucl ≠ (⊤ : ℝ≥0∞) := unitBallVolume_ne_top _
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin, eventually_mul_pow_lt_riemannianVolume_ball (I := I) p ha]
      with r hr h
    have hr' : 0 < r := hr
    exact (ENNReal.lt_div_iff_mul_lt (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr').ne'))
      (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr h
  · intro c hc
    obtain ⟨d, hωd, hdc⟩ := exists_between hc
    let b := (d / eucl).toReal
    have hbt : d / eucl ≠ (⊤ : ℝ≥0∞) := ENNReal.div_ne_top (hdc.trans_le le_top).ne hω₀
    have hb : 1 < b := by
      rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hbt]
      exact (ENNReal.lt_div_iff_mul_lt (.inl hω₀) (.inl hωt)).mpr (by rwa [one_mul])
    filter_upwards [self_mem_nhdsWithin,
      eventually_riemannianVolume_ball_bounds (I := I) p zero_lt_one hb] with r hr h
    have hr' : 0 < r := hr
    have hu := h.2
    rw [volume_ball_eq_unitBallVolume_mul _ hr', finrank_euclideanSpace_fin, ← mul_assoc,
      ENNReal.ofReal_toReal hbt, ENNReal.div_mul_cancel hω₀ hωt] at hu
    exact ((ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr').ne'))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr hu).trans_lt hdc

end FixedCentre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- A smooth Riemannian bundle has the continuity needed to form its native volume. -/
local instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

omit [IsRiemannianManifold I M] in
/-- A coordinate ball inside a Lipschitz chart gives a lower bound for the volume of the
corresponding metric ball whenever the chart Jacobian has a lower bound. -/
private theorem riemannianVolume_eball_lower_bound_of_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ F) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : F → M} {R : ℝ} {C : ℝ≥0} (hC : 1 < C)
    (hinj : InjOn f (Metric.ball 0 R))
    (hf : ∀ z ∈ Metric.ball (0 : F) R, MDifferentiableAt 𝓘(ℝ, F) I f z)
    (hLip : LipschitzOnWith C f (Metric.ball 0 R)) {a : ℝ}
    (hJ : ∀ z ∈ Metric.ball (0 : F) R, a ≤ riemannianJacobian (I := I) b f z)
    {w : F} (hw : w ∈ Metric.ball 0 (R / 2)) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2) :
    ENNReal.ofReal a * b.addHaar (Metric.ball w (r / (C : ℝ))) ≤
      riemannianVolume I M (Metric.eball (f w) (ENNReal.ofReal r)) := by
  have hC0 : 0 < (C : ℝ) := by exact_mod_cast zero_lt_one.trans hC
  have hfrac : r / (C : ℝ) ≤ R / 2 :=
    (div_le_self hr.le (by exact_mod_cast hC.le)).trans hrR
  have hsub : Metric.ball w (r / (C : ℝ)) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hw])
  have hwR : w ∈ Metric.ball (0 : F) R :=
    Metric.ball_subset_ball (by have := Metric.pos_of_mem_ball hw; linarith) hw
  have himage : f '' Metric.ball w (r / (C : ℝ)) ⊆
      Metric.eball (f w) (ENNReal.ofReal r) := by
    rintro _ ⟨z, hz, rfl⟩
    refine (hLip (hsub hz) hwR).trans_lt ?_
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by
      rw [mul_comm (C : ℝ)]
      exact (lt_div_iff₀ hC0).mp (Metric.mem_ball.mp hz))
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn hdim
    Metric.isOpen_ball.measurableSet (hinj.mono hsub) (fun z hz ↦ hf z (hsub hz)) (fun _ ↦ 1)
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at hcov
  calc
    _ = ∫⁻ _ in Metric.ball w (r / (C : ℝ)), ENNReal.ofReal a ∂b.addHaar := by simp
    _ ≤ ∫⁻ z in Metric.ball w (r / (C : ℝ)),
        ENNReal.ofReal (riemannianJacobian (I := I) b f z) ∂b.addHaar :=
      setLIntegral_mono' Metric.isOpen_ball.measurableSet
        (fun z hz ↦ ENNReal.ofReal_le_ofReal (hJ z (hsub hz)))
    _ = riemannianVolume I M (f '' Metric.ball w (r / (C : ℝ))) := hcov.symm
    _ ≤ _ := measure_mono himage

variable [I.Boundaryless]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The Jacobian of a normal chart is one at its centre and stays above any prescribed
constant less than one on a sufficiently small normal ball with a prescribed Lipschitz bound. -/
private theorem exists_normal_ball_jacobian_lower_bound (p : M) {C : ℝ≥0} (hC : 1 < C)
    {a : ℝ} (ha : a < 1)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p)) :
    ∃ R > 0, IsNormalDomain I M p (Metric.ball 0 R) ∧
      LipschitzOnWith C (riemannianExp I M p) (Metric.ball 0 R) ∧
      ∀ z ∈ Metric.ball (0 : TangentSpace I p) R,
        a ≤ riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) z := by
  have hnear := (eventually_riemannianJacobian_riemannianExp_bounds p b ha
    (show (1 : ℝ) < 2 by norm_num)).mono fun _ hz ↦ hz.1
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨R, hR, hn, hLip⟩ :=
    exists_isNormalDomain_ball_lipschitzOnWith_riemannianExp (I := I) p hC
  have hmin : 0 < min R δ := lt_min hR hδ
  have hsub := Metric.ball_subset_ball (x := (0 : TangentSpace I p)) (min_le_left R δ)
  refine ⟨min R δ, hmin, hn.ball hsub hmin, hLip.mono hsub, fun z hz ↦ ?_⟩
  exact (hδbound z (Metric.ball_subset_ball (min_le_right R δ) hz)).le

/-- Every centre has a neighbourhood on which all sufficiently small Riemannian balls have
volume at least a prescribed fraction `c < 1` of the Euclidean ball volume. The same radius
works for all centres in the neighbourhood and for every smaller positive radius. -/
theorem exists_pos_eventually_riemannianVolume_eball_lower_bound (p : M)
    {c : ℝ≥0} (hc : c < 1) :
    ∃ R > 0, ∀ᶠ y in 𝓝 p, ∀ r : ℝ, 0 < r → r ≤ R →
      (c : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) *
        ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolume I M (Metric.eball y (ENNReal.ofReal r)) := by
  let a : ℝ := ((c : ℝ) + 1) / 2
  have ha : a < 1 := by
    have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
    dsimp [a]
    linarith
  have hmargin : c < (c + 1) / 2 := by
    have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
    apply NNReal.coe_lt_coe.1
    push_cast
    linarith
  obtain ⟨C, hC, hCa⟩ := TauCeti.exists_one_lt_pow_mul_lt hmargin (Module.finrank ℝ E)
  rw [mul_comm] at hCa
  have hCa' : (c : ℝ≥0∞) * (C : ℝ≥0∞) ^ Module.finrank ℝ E ≤ ENNReal.ofReal a := by
    have hreal : (c : ℝ) * (C : ℝ) ^ Module.finrank ℝ E ≤ a := by
      exact_mod_cast hCa.le
    simpa only [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_pow C.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hreal
  have hC0 : 0 < (C : ℝ) := by exact_mod_cast zero_lt_one.trans hC
  let b := (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex
    (finCongr (finrank_tangentSpace (I := I) p))
  obtain ⟨R, hR, hn, hLip, hJ⟩ := exists_normal_ball_jacobian_lower_bound p hC ha b
  let : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  let : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hunit : b.toBasis.addHaar (Metric.ball (0 : TangentSpace I p) 1) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) := by
    rw [b.addHaar_eq_volume]
    have h := b.measurePreserving_repr.measure_preimage
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
    rw [LinearIsometryEquiv.preimage_ball, map_zero] at h
    exact h
  refine ⟨R / 2, half_pos hR, ?_⟩
  filter_upwards [(hn.ball (Metric.ball_subset_ball (by linarith)) (half_pos hR)).image_mem_nhds]
    with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  intro r hr hrR
  have h := riemannianVolume_eball_lower_bound_of_chart b.toBasis
    (finrank_tangentSpace (I := I) p) hC hn.injOn
    (fun z hz ↦ (contMDiffAt_riemannianExp (hn.subset_expDomain hz)).mdifferentiableAt (by simp))
    hLip hJ hw hr hrR
  rw [Measure.addHaar_ball_of_pos _ _ (div_pos hr hC0),
    finrank_tangentSpace (I := I) p, hunit] at h
  have hscalar := ENNReal.mul_mul_pow_le_mul_div_pow_mul
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1))
    (NNReal.coe_ne_zero.1 hC0.ne') hCa' (r := ENNReal.ofReal r)
  rw [← @ENNReal.ofReal_coe_nnreal C, ← ENNReal.ofReal_div_of_pos hC0,
    ← ENNReal.ofReal_pow (div_nonneg hr.le C.coe_nonneg)] at hscalar
  exact hscalar.trans h

/-- Uniform small-ball volume lower bounds hold on an open neighbourhood of a compact set of
centres. Any coefficient `c < 1` is allowed, with one positive radius for every centre and all
smaller positive radii. The compact set may be empty and the dimension may be zero. -/
theorem _root_.IsCompact.exists_pos_exists_isOpen_superset_riemannianVolume_eball_lower_bound
    {K : Set M} (hK : IsCompact K) {c : ℝ≥0} (hc : c < 1) :
    ∃ R > 0, ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, ∀ r : ℝ, 0 < r → r ≤ R →
      (c : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) *
        ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolume I M (Metric.eball x (ENNReal.ofReal r)) := by
  classical
  choose R hR hbound using fun x : M ↦
    exists_pos_eventually_riemannianVolume_eball_lower_bound (I := I) x hc
  choose U hUsub hUopen hUmem using fun x ↦ mem_nhds_iff.mp (hbound x)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUopen (fun x _ ↦ mem_iUnion.mpr ⟨x, hUmem x⟩)
  refine ⟨s.fold min 1 R, (Finset.lt_fold_min (0 : ℝ)).mpr
    ⟨zero_lt_one, fun x _ ↦ hR x⟩, ⋃ x ∈ s, U x, isOpen_iUnion fun x ↦
      isOpen_iUnion fun _ ↦ hUopen x, hs, ?_⟩
  intro x hx r hr hrR
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  exact hUsub y hxy r hr (hrR.trans
    ((Finset.fold_min_le (R y)).mpr (Or.inr ⟨y, hy, le_rfl⟩)))

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- On a closed Riemannian manifold, the closed balls of small radius `r` have volume at least a
constant times `r ^ n`, `n = dim M`, with one constant and one radius bound for all centres. -/
theorem exists_pos_mul_rpow_le_riemannianVolume_real_closedBall :
    ∃ κ > 0, ∃ R > 0, ∀ (x : M) (r : ℝ), 0 < r → r ≤ R →
      κ * r ^ (Module.finrank ℝ E : ℝ) ≤ (riemannianVolume I M).real (Metric.closedBall x r) := by
  obtain ⟨R, hR, U, -, hU, hbound⟩ :=
    (isCompact_univ (X := M)).exists_pos_exists_isOpen_superset_riemannianVolume_eball_lower_bound
      (I := I) (c := 1 / 2) (by norm_num)
  set V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : 0 < V := Metric.measure_ball_pos _ _ one_pos
  refine ⟨(((1 / 2 : ℝ≥0) : ℝ≥0∞) * V).toReal, ENNReal.toReal_pos (mul_ne_zero (by simp) hV0.ne')
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hV), R, hR, fun x r hr hrR ↦ ?_⟩
  have h := (hbound x (hU (mem_univ x)) r hr hrR).trans
    (measure_mono (Metric.eball_ofReal.trans_subset Metric.ball_subset_closedBall))
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ← Real.rpow_natCast] at h'

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- A smooth metric on a compact manifold has a uniform lower Euclidean volume ratio on all
sufficiently small intrinsic balls. Taking `c = 1 / 2` gives the small-ball input for initial
metric normalization before rescaling. The statement uses the metric's native Riemannian
volume on `WithMetric g` and allows disconnected and empty manifolds. -/
theorem exists_pos_riemannianVolume_eball_lower_bound
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ≥0} (hc : c < 1) :
    letI : EMetricSpace (TauCeti.WithMetric g) := .ofRiemannianMetric I (TauCeti.WithMetric g)
    ∃ R > 0, ∀ x : TauCeti.WithMetric g, ∀ r : ℝ, 0 < r → r ≤ R →
      (c : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) *
        ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          TauCeti.riemannianVolume I (TauCeti.WithMetric g)
            (Metric.eball x (ENNReal.ofReal r)) := by
  let : EMetricSpace (TauCeti.WithMetric g) := .ofRiemannianMetric I (TauCeti.WithMetric g)
  obtain ⟨R, hR, U, -, hU, hbound⟩ :=
    IsCompact.exists_pos_exists_isOpen_superset_riemannianVolume_eball_lower_bound
      (I := I) (isCompact_univ (X := TauCeti.WithMetric g)) hc
  exact ⟨R, hR, fun x ↦ hbound x (hU (mem_univ x))⟩

open TauCeti TauCeti.WithMetric in
/-- A compact smooth reference metric has a uniform positive volume ratio for intrinsic
balls up to any prescribed finite radius. -/
theorem exists_pos_riemannianVolume_eball_lower_bound_of_le
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (R : ℝ) :
    letI : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧ ∀ x : WithMetric g, ∀ r : ℝ, 0 < r → r ≤ R →
      κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolume I _ (Metric.eball x (ENNReal.ofReal r)) := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
  by_cases hR : R ≤ 0
  · exact ⟨1, zero_lt_one, ENNReal.one_lt_top,
      fun _ r hr hrR ↦ (hr.not_ge (hrR.trans hR)).elim⟩
  have hR := lt_of_not_ge hR
  obtain ⟨ε, hε, hsmall⟩ := g.exists_pos_riemannianVolume_eball_lower_bound
    (c := 1 / 2) (by norm_num)
  let δ := min ε R
  let n := Module.finrank ℝ E
  let C := ((1 / 2 : ℝ≥0) : ℝ≥0∞) * unitBallVolume n
  let q := ENNReal.ofReal (δ / R) ^ n
  have hδ : 0 < δ := lt_min hε hR
  have hq₁ : q ≤ 1 := pow_le_one₀ zero_le (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hR).2 (min_le_right _ _)))
  have hκC : C * q ≤ C := by simpa only [mul_one] using mul_le_mul_right hq₁ C
  have hκ : C * q = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (unitBallVolume n * q) := mul_assoc _ _ _
  refine ⟨C * q, ?_, ?_, ?_⟩
  · rw [hκ]
    exact ENNReal.mul_pos (by norm_num)
      (unitBallVolume_mul_ofReal_pow_ne_zero n (div_pos hδ hR))
  · rw [hκ]
    exact ENNReal.mul_lt_top (by norm_num)
      (unitBallVolume_mul_ofReal_pow_ne_top n (δ / R)).lt_top
  intro x r hr hrR
  have hsmall' (y : WithMetric g) (s : ℝ) (hs : 0 < s) (hsε : s ≤ ε) :
      C * ENNReal.ofReal s ^ n ≤ riemannianVolume I _ (Metric.eball y (ENNReal.ofReal s)) := by
    simpa only [C, n, unitBallVolume_def] using hsmall y s hs hsε
  by_cases h : r ≤ δ
  · exact (mul_le_mul_left hκC _).trans (hsmall' x r hr (h.trans (min_le_left _ _)))
  · have hδr := (not_le.mp h).le
    have hprod : q * ENNReal.ofReal r ^ n ≤ ENNReal.ofReal δ ^ n := by
      rw [← mul_pow, ← ENNReal.ofReal_mul (div_nonneg hδ.le hR.le)]
      gcongr
      calc
        δ / R * r ≤ δ / R * R := mul_le_mul_of_nonneg_left hrR (div_nonneg hδ.le hR.le)
        _ = δ := div_mul_cancel₀ _ hR.ne'
    calc
      C * q * ENNReal.ofReal r ^ n ≤ C * ENNReal.ofReal δ ^ n := by
        rw [mul_assoc]
        exact mul_le_mul_right hprod _
      _ ≤ riemannianVolume I _ (Metric.eball x (ENNReal.ofReal δ)) :=
        hsmall' x δ hδ (min_le_left _ _)
      _ ≤ _ := measure_mono (Metric.eball_subset_eball (ENNReal.ofReal_le_ofReal hδr))

end Bundle.ContMDiffRiemannianMetric
