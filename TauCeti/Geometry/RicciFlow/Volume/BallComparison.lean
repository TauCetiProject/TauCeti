/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.RicciFlow.Equation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.RicciFlow.DistanceDistortion
import TauCeti.Geometry.RicciFlow.MetricComparison.Completeness
import TauCeti.Geometry.RicciFlow.Volume.Comparison

/-!
# Additive ball volume comparison under Ricci flow

With one complete slice and an absolute Ricci bound, additive
distance distortion puts the later ball inside an earlier ball with an enlarged radius.
Scalar curvature need only be nonnegative on this fixed later ball between the two times.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Metric Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {a b K scale : ℝ}

variable [LindelofSpace M]

namespace IsRicciFlowOn

/-- Under an absolute Ricci bound, scalar nonnegativity on the terminal ball for `a < t < b`
gives an additive ball volume comparison, even with negative Ricci directions. -/
theorem riemannianVolume_ball_le_riemannianVolume_ball_add_of_abs_ricciTensor_le
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) (hK : 0 ≤ K) (hscale : 0 < scale) {c : ℝ} (hc : c ∈ S)
    (hcomplete : letI : MetricSpace (WithMetric (g c)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g c)))
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    (p : M) (r : ℝ)
    (hscalar : letI : MetricSpace (WithMetric (g b)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      ∀ t ∈ Ioo a b, ∀ x ∈ toWithMetric (g b) ⁻¹' ball (toWithMetric (g b) p) r,
        0 ≤ (g t).scalarCurvature x) :
    letI : MetricSpace (WithMetric (g a)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    letI : MetricSpace (WithMetric (g b)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    riemannianVolume I _ (ball (toWithMetric (g b) p) r) ≤
      riemannianVolume I _ (ball (toWithMetric (g a) p)
        (r + (2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale) * (b - a))) := by
  let : MetricSpace (WithMetric (g a)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : MetricSpace (WithMetric (g b)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let U : Set M := toWithMetric (g b) ⁻¹' ball (toWithMetric (g b) p) r
  borelize M
  have hU : MeasurableSet U := (isOpen_ball.preimage continuous_toWithMetric).measurableSet
  have hsub : Icc a b ⊆ S := hS.ordConnected.out ha hb
  have hfixed := ContMDiffRiemannianMetric.antitoneOn_riemannianVolume_of_scalarCurvature_nonneg
    (g := g) hU (fun t ht x _ v w ↦ by
      simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
        (hflow.mono hsub).hasDerivWithinAt t ht x v w)
    hscalar (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hterminal : ofWithMetric ⁻¹' U = ball (toWithMetric (g b) p) r := by
    ext q
    simp only [U, Set.mem_preimage, toWithMetric_ofWithMetric]
  rw [← hterminal]
  refine hfixed.trans (measure_mono ?_)
  intro q hq
  have hqb : dist (toWithMetric (g b) q.ofWithMetric) (toWithMetric (g b) p) < r :=
    mem_ball.mp hq
  have hdist := hflow.toReal_riemannianEDist_le_add_of_abs_ricciTensor_le hS ha hb hab hK hscale
    hc hcomplete hRic q.ofWithMetric p
  rw [← IsRiemannianManifold.dist_eq_toReal_riemannianEDist I,
    ← IsRiemannianManifold.dist_eq_toReal_riemannianEDist I] at hdist
  exact mem_ball.mpr (by
    simpa only [toWithMetric_ofWithMetric] using hdist.trans_lt (add_lt_add_left hqb _))

/-- With one complete slice, the absolute Ricci bound also ensures finiteness of the earlier
ball volume, giving the real comparison under the same scalar bound on the terminal ball. -/
theorem toReal_riemannianVolume_ball_le_toReal_riemannianVolume_ball_add_of_abs_ricciTensor_le
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) (hK : 0 ≤ K) (hscale : 0 < scale) {c : ℝ} (hc : c ∈ S)
    (hcomplete : letI : MetricSpace (WithMetric (g c)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g c)))
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    (p : M) (r : ℝ)
    (hscalar : letI : MetricSpace (WithMetric (g b)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      ∀ t ∈ Ioo a b, ∀ x ∈ toWithMetric (g b) ⁻¹' ball (toWithMetric (g b) p) r,
        0 ≤ (g t).scalarCurvature x) :
    letI : MetricSpace (WithMetric (g a)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    letI : MetricSpace (WithMetric (g b)) := TauCeti.MetricSpace.ofRiemannianMetric I _
    (riemannianVolume I _ (ball (toWithMetric (g b) p) r)).toReal ≤
      (riemannianVolume I _ (ball (toWithMetric (g a) p)
        (r + (2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale) * (b - a)))).toReal := by
  let : MetricSpace (WithMetric (g a)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  -- Propagate completeness to the earlier slice so its open balls have finite volume.
  let : CompleteSpace (WithMetric (g a)) :=
    hflow.completeSpace_withMetric_of_ricci_bound_on_balls hS hc ha hcomplete one_pos
      fun _ ↦ ⟨K, fun u hu z _ v ↦ hRic u hu z v⟩
  let : ProperSpace (WithMetric (g a)) := Manifold.properSpace_of_completeSpace I
  refine ENNReal.toReal_mono ?_
    (hflow.riemannianVolume_ball_le_riemannianVolume_ball_add_of_abs_ricciTensor_le
      hS ha hb hab hK hscale hc hcomplete hRic p r hscalar)
  exact measure_ball_ne_top

end IsRicciFlowOn

end TauCeti
