/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Guenther
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Ricci
public import TauCeti.MeasureTheory.Covering.PackingNumber
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# Volume and covering estimates within the injectivity radius

An injectivity-radius lower bound and a sectional-curvature upper bound give a lower
volume bound from the corresponding space form. A radial Ricci lower bound on a
containing normal ball gives an upper volume bound. Their quotient bounds the size
of a cover with separated centers inside the original ball.

* `modelBallVolume_le_riemannianVolume_ball_of_le_injectivityRadiusAt` gives the
  Günther lower bound from a pointwise sectional-curvature upper bound.
* `exists_pos_le_riemannianVolume_ball_of_le_injectivityRadius` gives one positive
  volume lower bound for every center at a fixed positive radius.
* `exists_finset_cover_ball_of_curvature_bounds` constructs the finite cover and
  bounds its cardinality by the quotient of model volumes.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.6.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

private local instance instIsContinuousRiemannianBundleNormalBallCovering :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

local notation "dim" => Module.finrank ℝ E
local notation "unitVolume" => volume (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) 1)

/-- Sectional curvature bounded above by `κ` on a ball within the injectivity radius
gives the model-volume lower bound on that ball. -/
theorem modelBallVolume_le_riemannianVolume_ball_of_le_injectivityRadiusAt
    {p : M} {r κ : ℝ} (hr : 0 < r) (hcap : 0 < κ → r ≤ Real.pi / Real.sqrt κ)
    (hinj : ENNReal.ofReal r ≤ injectivityRadiusAt I M p)
    (hsec : ∀ x ∈ Metric.ball p r, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ κ) :
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ENNReal.ofReal ((dim : ℝ) * modelBallVolume κ dim r) * unitVolume ≤
      riemannianVolume I M (Metric.ball p r) := by
  have hnormal := isNormalDomain_ball_of_le_injectivityRadiusAt hr hinj
  refine guenther_of_subset_expDomain hr hcap hnormal.subset_expDomain hnormal.injOn
    fun v hv t ht u hu ↦ ?_
  have htv := hnormal.smul_mem hv ht.1.le ht.2.le
  have himage := Set.mem_image_of_mem (riemannianExp I M p) htv
  rw [hnormal.image_riemannianExp_ball subset_rfl, Metric.eball_ofReal] at himage
  exact hsec _ himage u _ hu

/-- An upper sectional-curvature bound and a positive uniform injectivity radius give a
positive volume bound uniform over the centers of balls of any fixed positive radius. -/
theorem exists_pos_le_riemannianVolume_ball_of_le_injectivityRadius
    (hdim : 0 < dim) {R ρ κ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hinj : ENNReal.ofReal ρ ≤ injectivityRadius I M)
    (hsec : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ κ) :
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∃ c : ℝ, 0 < c ∧ ∀ x : M, ENNReal.ofReal c ≤ riemannianVolume I M (Metric.ball x R) := by
  let r := min (min R ρ) (Real.pi / (1 + Real.sqrt κ))
  have hr : 0 < r := lt_min (lt_min hR hρ) (div_pos Real.pi_pos (by positivity))
  have hrR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hcap (hκ : 0 < κ) : r ≤ Real.pi / Real.sqrt κ :=
    (min_le_right _ _).trans
      (div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr hκ) (by linarith))
  let c := ENNReal.ofReal ((dim : ℝ) * modelBallVolume κ dim r) * unitVolume
  have hc : 0 < c :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (mul_pos (Nat.cast_pos.mpr hdim) (modelBallVolume_pos dim hr hcap))).ne'
      (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  have hcfin : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  refine ⟨c.toReal, ENNReal.toReal_pos hc.ne' hcfin, fun x ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hcfin]
  exact (modelBallVolume_le_riemannianVolume_ball_of_le_injectivityRadiusAt (p := x) hr hcap
    ((ENNReal.ofReal_le_ofReal hrρ).trans (hinj.trans (injectivityRadius_le x)))
    (fun y _ ↦ hsec y)).trans (measure_mono (Metric.ball_subset_ball hrR))

/-- A pointwise Ricci lower bound on a normal ball gives the radial Ricci bound in the
volume comparison theorem. -/
private theorem riemannianVolume_ball_le_model_of_ricci_on_ball
    {p : M} {R κ : ℝ} (h : IsNormalDomain I M p (Metric.ball 0 R)) (hdim : 0 < dim)
    (hRic : ∀ x ∈ Metric.ball p R, ∀ v : TangentSpace I x,
      ((dim - 1 : ℕ) : ℝ) * κ * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    riemannianVolume I M (Metric.ball p R) ≤
      ENNReal.ofReal ((dim : ℝ) * modelBallVolume κ dim R) * unitVolume := by
  refine h.riemannianVolume_ball_le_model_of_ricci hdim subset_rfl fun v hv t ht ↦ ?_
  have htv := h.smul_mem hv ht.1.le ht.2.le
  have hdom := h.subset_expDomain htv
  have himage := Set.mem_image_of_mem (riemannianExp I M p) htv
  rw [h.image_riemannianExp_ball subset_rfl, Metric.eball_ofReal] at himage
  rw [← curveVelocity_riemannianExp_smul hdom]
  have hs := hRic _ himage (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t)
  have hspeed : ‖curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t‖ = ‖v‖ :=
    calc
      _ = ‖curveVelocity I (maximalGeodesic I M p v) t‖ :=
        congrArg (fun f : ℝ → M ↦ ‖curveVelocity I f t‖) (funext (riemannianExp_smul p v))
      _ = ‖v‖ :=
        norm_curveVelocity_maximalGeodesic (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  rwa [hspeed] at hs

/-- A ball has a finite closed-ball cover by centers in the ball if the half-radius balls
have a Günther lower volume bound and a containing normal ball has a Bishop upper volume bound.
The centers have pairwise disjoint closed half-radius balls. The cardinality bound is the
ratio of the two model volumes. -/
theorem exists_finset_cover_ball_of_curvature_bounds
    {p : M} {R S κlo κhi : ℝ} {ε : ℝ≥0} (hdim : 0 < dim)
    (hε : 0 < ε) (hmargin : R + (ε : ℝ) / 2 < S)
    (hcap : 0 < κhi → (ε : ℝ) / 2 ≤ Real.pi / Real.sqrt κhi)
    (hinj : ENNReal.ofReal S ≤ injectivityRadiusAt I M p)
    (hinjSmall : ∀ x ∈ Metric.ball p R,
      ENNReal.ofReal ((ε : ℝ) / 2) ≤ injectivityRadiusAt I M x)
    (hsec : ∀ x ∈ Metric.ball p S, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ κhi)
    (hRic : ∀ x ∈ Metric.ball p S, ∀ v : TangentSpace I x,
      ((dim - 1 : ℕ) : ℝ) * κlo * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    ∃ C : Finset M, (C : Set M) ⊆ Metric.ball p R ∧ IsCover ε (Metric.ball p R) C ∧
      (C : Set M).PairwiseDisjoint (fun x ↦ Metric.closedBall x ((ε : ℝ) / 2)) ∧
      (C.card : ℝ≥0∞) ≤ ENNReal.ofReal
        (modelBallVolume κlo dim S / modelBallVolume κhi dim ((ε : ℝ) / 2)) := by
  by_cases hR : 0 < R
  swap
  · rw [Metric.ball_eq_empty.mpr (not_lt.mp hR)]
    exact ⟨∅, by simp, by simp, by simp, by simp⟩
  let a := (dim : ℝ) * modelBallVolume κhi dim ((ε : ℝ) / 2)
  let b := (dim : ℝ) * modelBallVolume κlo dim S
  let μ := riemannianVolume I M
  have hεr : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  have hS : 0 < S := by linarith
  have hbig := riemannianVolume_ball_le_model_of_ricci_on_ball
    (isNormalDomain_ball_of_le_injectivityRadiusAt hS hinj) hdim hRic
  have hthin : cthickening ((ε : ℝ) / 2) (Metric.ball p R) ⊆ Metric.ball p S := by
    have hsub := ball_subset_closedBall.trans (closedBall_subset_cthickening_singleton p R)
    refine (cthickening_subset_of_subset _ hsub).trans
      ((cthickening_cthickening_subset hεr.le hR.le {p}).trans ?_)
    rw [cthickening_singleton p (add_nonneg hεr.le hR.le), add_comm]
    exact Metric.closedBall_subset_ball hmargin
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hdim) (modelBallVolume_pos dim hεr hcap)
  have hω : 0 < unitVolume := Metric.measure_ball_pos volume _ zero_lt_one
  have hωfin : unitVolume ≠ ⊤ := measure_ball_lt_top.ne
  have hμ : μ (cthickening ((ε : ℝ) / 2) (Metric.ball p R)) ≤ ENNReal.ofReal b * unitVolume :=
    (measure_mono hthin).trans hbig
  have hm (x : M) (hx : x ∈ Metric.ball p R) :
      ENNReal.ofReal a * unitVolume ≤ μ (Metric.closedBall x ((ε : ℝ) / 2)) := by
    have hsub : Metric.ball x ((ε : ℝ) / 2) ⊆ Metric.ball p S := fun y hy ↦
      Metric.mem_ball.mpr ((dist_triangle y x p).trans_lt
        (by linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]))
    exact (modelBallVolume_le_riemannianVolume_ball_of_le_injectivityRadiusAt hεr hcap
      (hinjSmall x hx) (fun y hy ↦ hsec y (hsub hy))).trans (measure_mono ball_subset_closedBall)
  obtain ⟨C, hC, hcover, hdisj, hcard⟩ :=
    exists_finset_isCover_pairwiseDisjoint_closedBall (μ := μ) (ε := ε) hm
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha).ne' hω.ne').ne'
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωfin) hμ)
  refine ⟨C, hC, hcover, hdisj, ?_⟩
  have hprod : (C.card : ℝ≥0∞) * ENNReal.ofReal a ≤ ENNReal.ofReal b := by
    have hc := hcard.trans hμ
    rw [← mul_assoc] at hc
    exact (ENNReal.mul_le_mul_iff_left hω.ne' hωfin).mp hc
  have hdiv :=
    (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr ha).ne')
      (.inl ENNReal.ofReal_ne_top)).2 hprod
  rw [← ENNReal.ofReal_div_of_pos ha] at hdiv
  have hd : (dim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  simpa only [a, b, mul_div_mul_left _ _ hd] using hdiv

end TauCeti.Manifold
