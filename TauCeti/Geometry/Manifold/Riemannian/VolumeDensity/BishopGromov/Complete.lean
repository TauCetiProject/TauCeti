/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Volume
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENNReal.Mul
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.NormalDomain
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Ricci.Comparison
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.CutPolar
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Bounds
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Bishop–Gromov comparison on complete manifolds

In a complete Riemannian manifold with a Ricci lower bound on a ball, the ratio of
ball volume to model ball volume is nonincreasing up to that radius. The proof integrates
the radial Jacobian up to the cut time and extends it by zero past that time. A global
Ricci lower bound gives comparison at all admissible radii. Under globally nonnegative
Ricci curvature, the comparison with the Euclidean model gives maximal-volume rigidity. On a
closed manifold, where Ricci curvature is bounded below, the comparison bounds the volume of every
ball by a constant times the `n`-th power of its radius.

## Main results

* `TauCeti.Manifold.antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_ricci`:
  comparison with the constant-curvature model up to a specified radius.
* `TauCeti.Manifold.antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_global_ricci`:
  comparison at all admissible radii under a global Ricci lower bound.
* `TauCeti.Manifold.riemannianVolume_ball_le_model_of_ricci`:
  the constant-curvature model bounds the volume of every ball in the comparison range.
* `TauCeti.Manifold.antitoneOn_riemannianVolume_ball_div_pow_of_ricci_nonneg`:
  comparison with the flat model.
* `TauCeti.Manifold.riemannianVolume_ball_div_pow_le_unitBallVolume_of_ricci_nonneg`:
  the Euclidean normalized volume bounds the normalized volume of every ball.
* `TauCeti.Manifold.riemannianVolume_ball_eq_unitBallVolume_mul_of_ricci_nonneg_of_tendsto`:
  if the normalized volume tends to the Euclidean value at infinity at one center,
  every positive-radius ball has exactly Euclidean volume.
* `TauCeti.Manifold.exists_forall_riemannianVolume_closedBall_le`: on a closed manifold of
  dimension `n`, the volume of every ball is at most a constant times the `n`-th power of its
  radius.

## References

* S. Zhu, *The comparison geometry of Ricci curvature*, in *Comparison Geometry*, MSRI
  Publications 30 (1997), Theorem 3.1 and Corollary 3.3(1).
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {p : M}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The polar Jacobian ratio decreases up to a nonterminal point on a unit ray. -/
private theorem antitoneOn_polarJacobianRatio_of_mem_nonterminalMinimizingVectors {κ R r : ℝ}
    (hRic : ∀ x ∈ ball p R, ∀ w : TangentSpace I x,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {u : TangentSpace I p} (hu : ‖u‖ = 1) (hr : 0 < r)
    (hv : r • u ∈ nonterminalMinimizingVectors (I := I) p R) :
    AntitoneOn (fun t : ℝ ↦ t ^ (Module.finrank ℝ E - 1) *
      LinearMap.normDet (U := TangentSpace I p)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u)).toLinearMap /
      curvatureSine κ t ^ (Module.finrank ℝ E - 1)) (Ioc 0 r) := by
  obtain ⟨U, hU, _, hUv⟩ := exists_convex_isNormalDomain_of_mem_nonterminalMinimizingVectors hv
  have hseg := hU.smul_mem_Icc_of_smul_mem hr hUv
  have hcurve : (fun t : ℝ ↦ riemannianExp I M p (t • u)) = maximalGeodesic I M p u :=
    funext (riemannianExp_smul p u)
  refine hU.antitoneOn_pow_mul_normDet_mfderiv_riemannianExp_smul_div_curvatureSine_pow_of_ricci
    u hseg fun t ht ↦ ?_
  have htI := mem_geodesicInterval_iff_smul_mem_expDomain.mpr
    (hU.subset_expDomain (hseg t (Ioo_subset_Icc_self ht)))
  have hrR : r < R := by
    have hvmin := nonterminalMinimizingVectors_subset_minimizingVectors hv
    have h := (mem_minimizingVectors.mp hvmin).1
    simpa only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one] using h
  have hball : maximalGeodesic I M p u t ∈ ball p R := by
    rw [← riemannianExp_smul, mem_ball, dist_comm]
    refine (dist_riemannianExp_le p (t • u)).trans_lt ?_
    simpa only [norm_smul, Real.norm_of_nonneg ht.1.le, hu, mul_one] using ht.2.trans hrR
  rw [hcurve, riemannianExp_smul]
  have hspeed := (norm_curveVelocity_maximalGeodesic htI).trans hu
  simpa only [hspeed, one_pow, mul_one] using
    hRic _ hball (curveVelocity I (maximalGeodesic I M p u) t)

/-- In dimension zero, all positive-radius balls at a fixed center have the same volume. -/
private theorem riemannianVolume_ball_eq_of_finrank_zero [CompleteSpace M] (p : M)
    (hdim : Module.finrank ℝ E = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    riemannianVolume I M (ball p s) = riemannianVolume I M (ball p t) := by
  borelize (TangentSpace I p)
  have : Subsingleton (TangentSpace I p) := Module.finrank_zero_iff.mp (by
    rw [finrank_tangentSpace, hdim])
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  have hvol (r : ℝ) : riemannianVolume I M (ball p r) =
      ∫⁻ v in nonterminalMinimizingVectors (I := I) p r,
        ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)
        ∂b.toBasis.addHaar := by
    simpa only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] using
      b.toBasis.setLIntegral_ball_eq_setLIntegral_nonterminalMinimizingVectors
        (I := I) (R := r) (fun q _ ↦ exists_riemannianExp_eq_and_norm_eq_dist
          (expDomain_eq_univ_of_completeSpace (I := I) p) q) (fun _ ↦ 1)
  have hset (r : ℝ) (hr : 0 < r) : nonterminalMinimizingVectors (I := I) p r = univ :=
    (show (nonterminalMinimizingVectors (I := I) p r).Nonempty from
      ⟨0, zero_mem_nonterminalMinimizingVectors hr⟩).eq_univ
  rw [hvol s, hvol t, hset s hs, hset t ht]

omit [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The capped cut time of the geodesic determined by a unit direction at `p`. -/
private def unitRayCutTime (u : sphere (0 : TangentSpace I p) 1) (R : ℝ) : ℝ :=
  rayCutTime (maximalGeodesic I M p u) {p} (geodesicInterval I M p u) R

omit [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The polar density along a unit ray, set to zero beyond the capped cut time. -/
private def cutPolarJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (u : sphere (0 : TangentSpace I p) 1)
    (R : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo 0 (unitRayCutTime u R)).indicator fun r ↦
    ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal
      (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) (r • (u : TangentSpace I p)))

/-- The ball volume at any smaller radius is the integral of the same cut polar density. -/
private theorem riemannianVolume_ball_eq_lintegral_cutPolarJacobian [CompleteSpace M]
    [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]
    [Nontrivial (TangentSpace I p)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    riemannianVolume I M (ball p r) = ∫⁻ u : sphere (0 : TangentSpace I p) 1,
      (∫⁻ x in Ioo 0 r, cutPolarJacobian b u R x) ∂b.toBasis.addHaar.toSphere := by
  have hcap (u : sphere (0 : TangentSpace I p) 1) :
      unitRayCutTime u r = min r (unitRayCutTime u R) := by
    simp only [unitRayCutTime]
    refine rayCutTime_eq_min_of_le hr hrR (fun a _ ha ↦ ?_)
      zero_mem_geodesicInterval (by simp [maximalGeodesic_zero])
    exact (lipschitzOnWith_maximalGeodesic.mono ha).weaken
      (by exact_mod_cast (norm_eq_of_mem_sphere u).le)
  have hc := b.toBasis.setLIntegral_ball_eq_lintegral_toSphere_lintegral_Ioo_rayCutTime
    (I := I) (R := r) (fun q _ ↦ exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := I) p) q) (φ := fun _ ↦ 1)
    (measurable_const.comp measurable_subtypeVal)
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one,
    finrank_tangentSpace] at hc
  rw [hc]
  congr 1
  funext u
  rw [cutPolarJacobian, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioo, max_self, min_comm, ← hcap u]
  simp only [unitRayCutTime]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The ratio stays antitone after the polar density is cut off. -/
private theorem antitoneOn_cutPolarJacobian_div {κ R : ℝ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (u : sphere (0 : TangentSpace I p) 1)
    (hRic : ∀ x ∈ ball p R, ∀ w : TangentSpace I x,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hwpos : ∀ r ∈ Ioo 0 R, 0 < curvatureSine κ r ^ (Module.finrank ℝ E - 1)) :
    AntitoneOn (fun r ↦ cutPolarJacobian b u R r /
      ENNReal.ofReal (curvatureSine κ r ^ (Module.finrank ℝ E - 1))) (Ioo 0 R) := by
  intro x hx y hy hxy
  by_cases hyc : y < unitRayCutTime u R
  · have hyc' := hyc
    rw [unitRayCutTime] at hyc'
    have hmono := antitoneOn_polarJacobianRatio_of_mem_nonterminalMinimizingVectors hRic
      (norm_eq_of_mem_sphere u) hy.1
      ((smul_mem_nonterminalMinimizingVectors_iff_lt_rayCutTime (norm_eq_of_mem_sphere u)
        hy.1).2 hyc') ⟨hx.1, hxy⟩ ⟨hy.1, le_rfl⟩ hxy
    have hy' : y ∈ Ioo 0 (unitRayCutTime u R) := ⟨hy.1, hyc⟩
    have hx' : x ∈ Ioo 0 (unitRayCutTime u R) := ⟨hx.1, hxy.trans_lt hyc⟩
    simp only [cutPolarJacobian, indicator_of_mem hy', indicator_of_mem hx',
      riemannianJacobian_eq_normDet b]
    exact ENNReal.ofReal_mul_div_le_of_le (pow_nonneg hy.1.le _) (pow_nonneg hx.1.le _)
      (hwpos y hy) (hwpos x hx) hmono
  · have hnot : y ∉ Ioo 0 (unitRayCutTime u R) := fun h ↦ hyc h.2
    simp only [cutPolarJacobian, indicator_of_notMem hnot, ENNReal.zero_div, zero_le]

/-- **Bishop–Gromov comparison on a ball.** A Ricci lower bound `(n - 1) * κ` on
the open ball of radius `R` makes the ratio of ball volume to normalized model ball volume
antitone on positive radii up to `R`. In dimension at least two when `κ > 0`, the radii are
also at most the first model zero. -/
theorem antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_ricci [CompleteSpace M]
    (p : M) {κ R : ℝ}
    (hRic : ∀ x ∈ ball p R, ∀ w : TangentSpace I x,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w) :
    AntitoneOn (fun r ↦ riemannianVolume I M (ball p r) /
      ENNReal.ofReal (modelBallVolume κ (Module.finrank ℝ E) r))
      {r | 0 < r ∧ r ≤ R ∧ (1 < Module.finrank ℝ E → 0 < κ → r ≤ Real.pi / Real.sqrt κ)} := by
  intro s hs t ht hst
  let n := Module.finrank ℝ E
  -- Unfold membership to access positivity and the conditional model-radius bound.
  change 0 < s ∧ s ≤ R ∧ (1 < n → 0 < κ → s ≤ Real.pi / Real.sqrt κ) at hs
  change 0 < t ∧ t ≤ R ∧ (1 < n → 0 < κ → t ≤ Real.pi / Real.sqrt κ) at ht
  -- Expose the two applications of the ratio for substitution of the ball-volume formulas.
  change riemannianVolume I M (ball p t) / ENNReal.ofReal (modelBallVolume κ n t) ≤
    riemannianVolume I M (ball p s) / ENNReal.ofReal (modelBallVolume κ n s)
  by_cases hdim : 0 < n
  swap
  · rw [Nat.eq_zero_of_not_pos hdim, modelBallVolume_zero_dim, modelBallVolume_zero_dim,
      riemannianVolume_ball_eq_of_finrank_zero p (Nat.eq_zero_of_not_pos hdim) hs.1 ht.1]
    exact ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal hst)
  borelize (TangentSpace I p)
  have : Nontrivial (TangentSpace I p) := Module.nontrivial_of_finrank_pos (by
    rwa [finrank_tangentSpace])
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  let S := sphere (0 : TangentSpace I p) 1
  let w (r : ℝ) := ENNReal.ofReal (curvatureSine κ r ^ (n - 1))
  have hw : Measurable w := ((contDiff_curvatureSine κ).continuous.pow _).measurable.ennreal_ofReal
  have hwpos (r : ℝ) (hr : r ∈ Ioo 0 t) := curvatureSine_pow_pos (κ := κ) n hr.1
    fun hd hk ↦ hr.2.trans_le (ht.2.2 hd hk)
  have hbound (r : ℝ) (hr : r ∈ Ioc 0 t) (hd : 1 < n) (hk : 0 < κ) :=
    hr.2.trans (ht.2.2 hd hk)
  have hmodel (r : ℝ) (hr : r ∈ Ioc 0 t) :=
    ofReal_modelBallVolume_eq_lintegral_Ioo (κ := κ) n hr.1.le (hbound r hr)
  have hms : s ∈ Ioc 0 t := ⟨hs.1, hst⟩
  have hmt : t ∈ Ioc 0 t := ⟨ht.1, le_rfl⟩
  have hpos (r : ℝ) (hr : r ∈ Ioc 0 t) : (∫⁻ x in Ioo 0 r, w x) ≠ 0 :=
    hmodel r hr ▸ (ENNReal.ofReal_pos.mpr (modelBallVolume_pos n hr.1 (hbound r hr))).ne'
  have hmono := antitoneOn_lintegral_setLIntegral_Ioo_div
    (μ := b.toBasis.addHaar.toSphere) (ν := volume) (a := 0) hw
    (fun x hx ↦ (ENNReal.ofReal_pos.mpr (hwpos x hx)).ne') (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (fun u : S ↦ antitoneOn_cutPolarJacobian_div b u
      (fun x hx ↦ hRic x (ball_subset_ball ht.2.1 hx)) hwpos) hpos
    (fun r hr ↦ hmodel r hr ▸ ENNReal.ofReal_ne_top) hms hmt hst
  rw [riemannianVolume_ball_eq_lintegral_cutPolarJacobian b ht.1.le (le_refl t),
    riemannianVolume_ball_eq_lintegral_cutPolarJacobian b hs.1.le hst,
    hmodel t hmt, hmodel s hms]
  exact hmono

/-- **Global Bishop–Gromov comparison.** A global Ricci lower bound `(n - 1) * κ`
makes the volume ratio antitone on all admissible positive radii. -/
theorem antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_global_ricci [CompleteSpace M]
    (p : M) {κ : ℝ}
    (hRic : ∀ x : M, ∀ w : TangentSpace I x,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w) :
    AntitoneOn (fun r ↦ riemannianVolume I M (ball p r) /
      ENNReal.ofReal (modelBallVolume κ (Module.finrank ℝ E) r))
      {r | 0 < r ∧ (1 < Module.finrank ℝ E → 0 < κ → r ≤ Real.pi / Real.sqrt κ)} := by
  intro s hs t ht hst
  exact antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_ricci p (R := t)
    (fun x _ ↦ hRic x) ⟨hs.1, hst, hs.2⟩ ⟨ht.1, le_rfl, ht.2⟩ hst

/-- Nonnegative Ricci curvature on a ball of radius `R` makes ball volume divided by
radius to the dimension antitone on positive radii up to `R`. -/
theorem antitoneOn_riemannianVolume_ball_div_pow_of_ricci_nonneg [CompleteSpace M]
    (p : M) {R : ℝ}
    (hRic : ∀ x ∈ ball p R, ∀ w : TangentSpace I x,
      0 ≤ (leviCivitaConnection I M).ricciTensor x w w) :
    AntitoneOn (fun r ↦ riemannianVolume I M (ball p r) /
      ENNReal.ofReal r ^ Module.finrank ℝ E) (Ioc 0 R) := by
  intro s hs t ht hst
  let n := Module.finrank ℝ E
  by_cases hn : n = 0
  · have hdim : Module.finrank ℝ E = 0 := hn
    simpa only [hdim, pow_zero, div_one] using
      (riemannianVolume_ball_eq_of_finrank_zero (I := I) p hn hs.1 ht.1).ge
  have hm := antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_ricci (I := I) (κ := 0) p
    (by simpa only [mul_zero, zero_mul] using hRic)
    (show s ∈ _ from ⟨hs.1, hs.2, fun _ h ↦ (lt_irrefl 0 h).elim⟩)
    (show t ∈ _ from ⟨ht.1, ht.2, fun _ h ↦ (lt_irrefl 0 h).elim⟩) hst
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  -- Expose the two applications of the ratio to rewrite the flat model volume.
  change riemannianVolume I M (ball p t) / ENNReal.ofReal (modelBallVolume 0 n t) ≤
    riemannianVolume I M (ball p s) / ENNReal.ofReal (modelBallVolume 0 n s) at hm
  rw [div_ofReal_modelBallVolume_zero_curvature (Nat.pos_of_ne_zero hn),
    div_ofReal_modelBallVolume_zero_curvature (Nat.pos_of_ne_zero hn),
    ENNReal.ofReal_pow ht.1.le, ENNReal.ofReal_pow hs.1.le] at hm
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hn').ne' ENNReal.ofReal_ne_top).mp hm

/-- **Bishop volume comparison.** In positive dimension, the volume of a ball in a complete
manifold is bounded by that of the model if the Ricci lower bound holds on that open ball.
If `κ > 0` and the dimension is at least two, the radius must be at most `π / √κ`. -/
theorem riemannianVolume_ball_le_model_of_ricci [CompleteSpace M] (p : M)
    (hdim : 0 < Module.finrank ℝ E) {κ r : ℝ}
    (hRic : ∀ x ∈ ball p r, ∀ w : TangentSpace I x,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hb : 1 < Module.finrank ℝ E → 0 < κ → r ≤ Real.pi / Real.sqrt κ) :
    riemannianVolume I M (ball p r) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * modelBallVolume κ (Module.finrank ℝ E) r) *
        unitBallVolume (Module.finrank ℝ E) := by
  by_cases! hr : r ≤ 0
  · simp only [Metric.ball_eq_empty.mpr hr, measure_empty, zero_le]
  let n := Module.finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hdim
  have hmodel := modelBallVolume_pos (κ := κ) n hr hb
  rw [ENNReal.ofReal_mul hn.le, mul_right_comm, ← ENNReal.div_le_iff_le_mul
    (.inl (ENNReal.ofReal_pos.mpr hmodel).ne') (.inl ENNReal.ofReal_ne_top)]
  have hlim := (tendsto_modelBallVolume_div_pow_zero κ n).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Ioi 0 ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))
  have hmodelLim := (ENNReal.continuous_ofReal.tendsto _).comp hlim
  have hquot := ENNReal.Tendsto.div (tendsto_riemannianVolume_ball_div_pow_nhdsGT_zero (I := I) p)
    (.inr (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hn)).ne') hmodelLim (.inl ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one, one_div, ENNReal.div_eq_inv_mul,
    inv_inv] at hquot
  apply ge_of_tendsto hquot
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds]
    with s hs hsr
  have hs' : 0 < s := hs
  have hP₀ : ENNReal.ofReal s ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs').ne'
  have hPt : ENNReal.ofReal s ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- Expose the two normalized volumes to cancel their common radial power.
  change _ ≤ riemannianVolume I M (ball p s) / ENNReal.ofReal s ^ n /
    ENNReal.ofReal (modelBallVolume κ n s / s ^ n)
  rw [ENNReal.ofReal_div_of_pos (pow_pos hs' n), ENNReal.ofReal_pow hs'.le]
  calc
    _ ≤ riemannianVolume I M (ball p s) / ENNReal.ofReal (modelBallVolume κ n s) :=
      antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_ricci p hRic
        (show s ∈ _ from ⟨hs', hsr.le, fun hd hk ↦ hsr.le.trans (hb hd hk)⟩)
        (show r ∈ _ from ⟨hr, le_rfl, hb⟩) hsr.le
    _ = _ := (ENNReal.div_div_div_cancel_right hP₀ hPt).symm

/-- The normalized volume of a ball in a complete manifold is bounded by the
Euclidean normalized volume if Ricci curvature is nonnegative on that open ball. -/
theorem riemannianVolume_ball_div_pow_le_unitBallVolume_of_ricci_nonneg [CompleteSpace M]
    (p : M) {r : ℝ}
    (hRic : ∀ x ∈ ball p r, ∀ w : TangentSpace I x,
      0 ≤ (leviCivitaConnection I M).ricciTensor x w w) :
    riemannianVolume I M (ball p r) / ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      unitBallVolume (Module.finrank ℝ E) := by
  by_cases! hr : r ≤ 0
  · simp only [Metric.ball_eq_empty.mpr hr, measure_empty, ENNReal.zero_div, zero_le]
  by_cases hn : 0 < Module.finrank ℝ E
  · have h := riemannianVolume_ball_le_model_of_ricci (I := I) (κ := 0) p hn
      (by simpa only [mul_zero, zero_mul] using hRic) (r := r) (by simp)
    rw [modelBallVolume_zero_curvature hn.ne', mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',
      ENNReal.ofReal_pow hr.le, mul_comm] at h
    exact (ENNReal.div_le_iff_le_mul (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'))
      (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr h
  apply ge_of_tendsto (tendsto_riemannianVolume_ball_div_pow_nhdsGT_zero (I := I) p)
  filter_upwards [self_mem_nhdsWithin] with s hs
  simpa only [Nat.eq_zero_of_not_pos hn, pow_zero, div_one] using
    (riemannianVolume_ball_eq_of_finrank_zero (I := I) p (Nat.eq_zero_of_not_pos hn) hs hr).ge

/-- Maximal asymptotic volume at one center of a complete manifold with nonnegative
Ricci curvature forces exact Euclidean volume for every positive-radius ball. -/
theorem riemannianVolume_ball_eq_unitBallVolume_mul_of_ricci_nonneg_of_tendsto [CompleteSpace M]
    (p : M)
    (hRic : ∀ x : M, ∀ w : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hmax : Tendsto (fun r : ℝ ↦ riemannianVolume I M (ball p r) /
      ENNReal.ofReal r ^ Module.finrank ℝ E) atTop
      (𝓝 (unitBallVolume (Module.finrank ℝ E))))
    (q : M) {r : ℝ} (hr : 0 < r) :
    riemannianVolume I M (ball q r) =
      unitBallVolume (Module.finrank ℝ E) * ENNReal.ofReal r ^ Module.finrank ℝ E := by
  let n := Module.finrank ℝ E
  let eucl := unitBallVolume n
  let V (x : M) (s : ℝ) := riemannianVolume I M (ball x s)
  let P (s : ℝ) := ENNReal.ofReal s ^ n
  have hP₀ {s : ℝ} (hs : 0 < s) : P s ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne'
  have hPt (s : ℝ) : P s ≠ (⊤ : ℝ≥0∞) := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hmono (x : M) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
      V x t / P t ≤ V x s / P s :=
    antitoneOn_riemannianVolume_ball_div_pow_of_ricci_nonneg x (R := t) (fun y _ ↦ hRic y)
      ⟨hs, hst⟩ ⟨hs.trans_le hst, le_rfl⟩ hst
  have hupper := fun x s ↦
    riemannianVolume_ball_div_pow_le_unitBallVolume_of_ricci_nonneg x (r := s) (fun y _ ↦ hRic y)
  have hp (s : ℝ) (hs : 0 < s) : V p s = eucl * P s := by
    have hlo : eucl ≤ V p s / P s := by
      apply le_of_tendsto hmax
      filter_upwards [eventually_ge_atTop s] with t ht
      exact hmono p hs ht
    have heq := le_antisymm (hupper p s) hlo
    exact (ENNReal.div_mul_cancel (hP₀ hs) (hPt s)).symm.trans (congrArg (· * P s) heq)
  let d := dist p q
  have hlim : Tendsto (fun s : ℝ ↦ eucl * P (1 - d / s)) atTop (𝓝 eucl) := by
    have hreal : Tendsto (fun s : ℝ ↦ 1 - d / s) atTop (𝓝 1) := by
      simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.const_div_atTop d)
    have hcont : Continuous (fun x : ℝ ↦ eucl * P x) :=
      (ENNReal.continuous_const_mul (unitBallVolume_ne_top n)).comp
        ((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal)
    have h := (hcont.tendsto (1 : ℝ)).comp hreal
    -- Expose the composed function and its value at the limiting scale one.
    change Tendsto (fun s : ℝ ↦ eucl * P (1 - d / s)) atTop (𝓝 (eucl * P 1)) at h
    simpa only [P, ENNReal.ofReal_one, one_pow, mul_one] using h
  have hlow : eucl ≤ V q r / P r := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop d, eventually_ge_atTop r] with s hds hrs
    have hs := hr.trans_le hrs
    have hsub : ball p (s - d) ⊆ ball q s :=
      Metric.ball_subset_ball' (by dsimp [d]; linarith)
    have hpquot : P (s - d) / P s = P (1 - d / s) := by
      dsimp only [P]
      rw [ENNReal.div_eq_inv_mul, ENNReal.inv_pow, ← mul_pow, ← ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_div_of_pos hs, sub_div, div_self hs.ne']
    calc
      eucl * P (1 - d / s) = V p (s - d) / P s := by
        rw [← hpquot, ← mul_div_assoc, hp _ (sub_pos.mpr hds)]
      _ ≤ V q s / P s := ENNReal.div_le_div (measure_mono hsub) le_rfl
      _ ≤ V q r / P r := hmono q hr hrs
  have heq := le_antisymm (hupper q r) hlow
  exact (ENNReal.div_mul_cancel (hP₀ hr) (hPt r)).symm.trans (congrArg (· * P r) heq)

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- On a compact manifold, the Ricci lower bound of Bishop comparison holds with a curvature
`-K ≤ 0`. -/
private theorem exists_nonneg_forall_mul_neg_le_ricciTensor :
    ∃ K, 0 ≤ K ∧ ∀ (y : M) (w : TangentSpace I y),
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * -K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor y w w := by
  obtain ⟨K, hK, hRic⟩ := (leviCivitaConnection I M).exists_bound_abs_ricciTensor_unit_of_isCompact
    (isCompact_univ (X := M))
  refine ⟨K, hK, fun y w ↦ ?_⟩
  rcases Nat.lt_or_ge 1 (Module.finrank ℝ E) with h2 | h1
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    -- Apply the bound to the unit vector `w / ‖w‖`.
    have h := (abs_le.1 (hRic y (mem_univ y) (‖w‖⁻¹ • w)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']))).1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have hsq : ‖w‖⁻¹ * (‖w‖⁻¹ * (leviCivitaConnection I M).ricciTensor y w w) =
        (leviCivitaConnection I M).ricciTensor y w w / ‖w‖ ^ 2 := by
      field_simp
    rw [hsq, le_div_iff₀ (by positivity)] at h
    have hn1 : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E - 1)
    nlinarith [mul_nonneg hK (sq_nonneg ‖w‖)]
  · rw [show Module.finrank ℝ E - 1 = 0 by omega, ricciTensor_eq_zero_of_finrank_le_one _ _ h1]
    simp

/-- **Volume growth of balls.** The balls of a closed Riemannian manifold of dimension `n` have
volume at most a constant times the `n`-th power of the radius, for every centre and every
radius `r > 0`. -/
theorem exists_forall_riemannianVolume_closedBall_le [I.Boundaryless] [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] :
    ∃ C : ℝ≥0, ∀ (x : M) (r : ℝ), 0 < r →
      riemannianVolume I M (closedBall x r) ≤
        C * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) := by
  set n := Module.finrank ℝ E
  suffices h : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      riemannianVolume I M (closedBall x r) ≤ C * ENNReal.ofReal (r ^ (n : ℝ)) by
    obtain ⟨C, hC, hsmall⟩ := h
    exact exists_measure_closedBall_le_of_forall_mem (s := univ) (by simp) hC (by positivity)
      (by norm_num) fun x _ ↦ hsmall x
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- In dimension zero the total volume is a bound.
    refine ⟨riemannianVolume I M univ, measure_ne_top _ _, fun x r _ _ ↦ ?_⟩
    rw [hn, Nat.cast_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    exact measure_mono (subset_univ _)
  -- In positive dimension, compare with the model of curvature `-K`, where Ricci `≥ -K`.
  obtain ⟨K, hK, hRic⟩ := exists_nonneg_forall_mul_neg_le_ricciTensor (I := I) (M := M)
  set v := modelBallVolume (-K) n 1
  have hv : 0 ≤ v := modelBallVolume_nonneg n zero_le_one fun h ↦ absurd h (by linarith)
  refine ⟨ENNReal.ofReal (n * v * 2 ^ n) * unitBallVolume n,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unitBallVolume_ne_top n), fun x r hr hr2 ↦ ?_⟩
  have h2r : 0 < 2 * r := by positivity
  have hball := riemannianVolume_ball_le_model_of_ricci (I := I) (κ := -K) (r := 2 * r) x hn
    (fun y _ w ↦ hRic y w) fun _ h ↦ absurd h (by linarith)
  -- By scaling, the model ball of radius `2 r ≤ 1` has volume at most `(2 r) ^ n v`.
  have hmodel : modelBallVolume (-K) n (2 * r) ≤ (2 * r) ^ n * v := by
    have hscale := modelBallVolume_div_sq_mul (-K * (2 * r) ^ 2) (2 * r) 1 hn.ne'
    rw [mul_div_cancel_right₀ _ (by positivity), mul_one] at hscale
    rw [hscale]
    refine mul_le_mul_of_nonneg_left (modelBallVolume_le_modelBallVolume_of_ge n ?_ zero_le_one
      fun h ↦ absurd h (not_lt.2 (by nlinarith))) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ h2r.le (by linarith) : (2 * r) ^ 2 ≤ 1) hK]
  calc riemannianVolume I M (closedBall x r) ≤ riemannianVolume I M (ball x (2 * r)) :=
        measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ ENNReal.ofReal (n * modelBallVolume (-K) n (2 * r)) * unitBallVolume n := hball
    _ ≤ ENNReal.ofReal (n * v * 2 ^ n * r ^ n) * unitBallVolume n := by
        gcongr ENNReal.ofReal ?_ * _
        rw [mul_pow] at hmodel
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ = _ := by
        rw [Real.rpow_natCast, ENNReal.ofReal_mul (by positivity)]
        ring

end TauCeti.Manifold
