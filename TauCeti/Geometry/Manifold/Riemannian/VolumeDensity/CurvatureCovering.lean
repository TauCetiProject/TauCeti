/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Guenther
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Ricci
public import TauCeti.MeasureTheory.Covering.PackingNumber

/-!
# Covering estimates from curvature and injectivity radius bounds

In positive dimension, sectional curvature at most `κhi` and Ricci curvature at least
`(n - 1) κlo` on `ball p S`, together with an injectivity radius of at least `S` at `p` and at
least `ε / 2` on `ball p R`, bound the cardinality of a closed `ε`-ball cover of `ball p R` by
the quotient of model volumes. The cover has centers in `ball p R` and pairwise disjoint
closed half-radius balls. The scale `ε` must be positive, with `R + ε / 2 < S` and
`ε / 2 ≤ π / √κhi` when `κhi > 0`.

The cardinality estimate supplies uniform total boundedness at scales with uniform curvature
and injectivity radius bounds, as needed in the construction of complete pointed limits.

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

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

local notation "dim" => Module.finrank ℝ E
local notation "unitVolume" => volume (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) 1)

/-- In positive dimension suppose sectional curvature is at most `κhi` and Ricci curvature
is at least `(n - 1) κlo` on `ball p S`, the injectivity radius is at least `S` at `p` and at
least `ε / 2` on `ball p R`, and `R + ε / 2 < S`. For `ε > 0`, with half-radius at most
`π / √κhi` when `κhi > 0`, the smaller ball has a finite closed `ε`-ball cover by centers
in the ball with pairwise disjoint closed half-radius balls, and cardinality at most the
ratio of the corresponding model volumes. -/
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
  have hbig := IsNormalDomain.riemannianVolume_ball_le_model_of_ricci_on_ball
    (isNormalDomain_ball_of_le_injectivityRadiusAt hS hinj) hdim hRic
  have hthin : cthickening ((ε : ℝ) / 2) (Metric.ball p R) ⊆ Metric.ball p S := by
    have hsub := ball_subset_closedBall.trans (closedBall_subset_cthickening_singleton p R)
    refine (cthickening_subset_of_subset _ hsub).trans
      ((cthickening_cthickening_subset hεr.le hR.le {p}).trans ?_)
    rw [cthickening_singleton p (add_nonneg hεr.le hR.le), add_comm]
    exact Metric.closedBall_subset_ball hmargin
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hdim) (modelBallVolume_pos dim hεr (fun _ ↦ hcap))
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
