/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.MetricComparison.Local
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Ricci
import TauCeti.Topology.EMetricSpace.LocalComparison
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.NormNum

/-!
# Completeness of Ricci flow slices under local curvature control

A radius-local Ricci bound gives a multiplicative distance comparison from the tested
time slice to a complete reference slice. Completeness then transfers in the common
manifold topology. Bounds are required on the same spatial set throughout the time interval.

## References

* P. Topping, *Remarks on Hamilton's Compactness Theorem*, Theorem 1.7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T3Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {s t : ℝ}

/-- A complete reference slice transfers completeness to a second time slice if the Ricci
curvature is bounded throughout the intervening time set on each fixed-radius ball of
the second slice. The bound may depend on the center of the ball. -/
theorem IsRicciFlowOn.completeSpace_withMetric_of_ricci_bound_on_balls
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) (hs : s ∈ S) (ht : t ∈ S)
    (hcomplete :
      letI : PseudoEMetricSpace (WithMetric (g s)) := .ofRiemannianMetric I (WithMetric (g s))
      CompleteSpace (WithMetric (g s)))
    {r : ℝ≥0} (hr : 0 < r)
    (hbound : ∀ p : M, ∃ K : ℝ, ∀ u ∈ S, ∀ z : M,
      riemannianEDist I (toWithMetric (g t) p) (toWithMetric (g t) z) < 4 * r →
      ∀ v : TangentSpace I z, |(g u).ricciTensor z v v| ≤ K * (g u).inner z v v) :
    letI : PseudoEMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I (WithMetric (g t))
    CompleteSpace (WithMetric (g t)) := by
  let : PseudoEMetricSpace (WithMetric (g s)) := .ofRiemannianMetric I (WithMetric (g s))
  let d₁ : PseudoEMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I (WithMetric (g t))
  let e := (diffeomorphWithMetric (g t) (g s) 1).toHomeomorph
  let d₀ := PseudoEMetricSpace.induced e (inferInstance : PseudoEMetricSpace (WithMetric (g s)))
  have hc₀ : @CompleteSpace (WithMetric (g t)) d₀.toUniformSpace := by
    let : PseudoEMetricSpace (WithMetric (g t)) := d₀
    let e₀ : WithMetric (g t) ≃ᵢ WithMetric (g s) := ⟨e.toEquiv, fun _ _ ↦ rfl⟩
    exact e₀.completeSpace_iff.mpr hcomplete
  have hcont : @Continuous (WithMetric (g t)) (WithMetric (g t))
      d₀.toUniformSpace.toTopologicalSpace d₁.toUniformSpace.toTopologicalSpace id := by
    -- Expose the induced reference topology to apply the homeomorphism's inducing equation.
    change @Continuous _ _ (TopologicalSpace.induced e (instTopologicalSpace (g s)))
      (instTopologicalSpace (g t)) id
    rw [← e.isInducing.eq_induced]
    exact continuous_id
  refine d₀.completeSpace_of_continuous_local_edist_bound d₁ hc₀ hcont r
    (ENNReal.coe_pos.mpr hr) fun p ↦ ?_
  obtain ⟨K, hK⟩ := hbound p.ofWithMetric
  let C : ℝ≥0 := ⟨Real.exp (K * |s - t|), Real.exp_nonneg _⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal (Real.exp (K * |s - t|)) :=
    ENNReal.ofReal_coe_nnreal.symm
  refine ⟨C, fun x y hx hy ↦ ?_⟩
  have hbudget : d₁.edist p x + d₁.edist x y < (4 : ℝ≥0∞) * r := by
    have hx' : d₁.edist p x ≤ r := (d₁.edist_comm p x).trans_le hx
    have hy' : d₁.edist p y ≤ r := (d₁.edist_comm p y).trans_le hy
    calc
      d₁.edist p x + d₁.edist x y ≤ d₁.edist p x + (d₁.edist p x + d₁.edist p y) := by
        rw [d₁.edist_comm p x]
        exact add_le_add le_rfl (d₁.edist_triangle x p y)
      _ ≤ (r : ℝ≥0∞) + (r + r) := add_le_add hx' (add_le_add hx' hy')
      _ = 3 * (r : ℝ≥0∞) := by
        rw [show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num, add_mul, add_mul, one_mul]
      _ < 4 * (r : ℝ≥0∞) := by
        exact_mod_cast (mul_lt_mul_of_pos_right (show (3 : ℝ≥0) < 4 by norm_num) hr)
  have hed₁ (x y : WithMetric (g t)) : d₁.edist x y = riemannianEDist I x y := rfl
  have hed₀ (x y : WithMetric (g t)) : d₀.edist x y = riemannianEDist I (e x) (e y) := rfl
  have hdist := hflow.riemannianEDist_le_exp_mul_of_ricci_bound_on_ball
    hS ht hs (p := p.ofWithMetric) (x := x.ofWithMetric) (y := y.ofWithMetric)
    (by simpa only [toWithMetric_ofWithMetric, hed₁] using hbudget)
    hK
  simpa only [hed₀, hed₁, e, Diffeomorph.coe_toHomeomorph, diffeomorphWithMetric_apply,
    toWithMetric_ofWithMetric, hC]
    using hdist

/-- Full Riemann curvature bounds on fixed-radius balls of the second time slice suffice
for completeness when the reference time slice is complete. -/
theorem IsRicciFlowOn.completeSpace_withMetric_of_riemannCurvatureNorm_bound_on_balls
    (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) (hs : s ∈ S) (ht : t ∈ S)
    (hcomplete :
      letI : PseudoEMetricSpace (WithMetric (g s)) := .ofRiemannianMetric I (WithMetric (g s))
      CompleteSpace (WithMetric (g s)))
    {r : ℝ≥0} (hr : 0 < r)
    (hbound : ∀ p : M, ∃ K : ℝ, ∀ u ∈ S, ∀ z : M,
      riemannianEDist I (toWithMetric (g t) p) (toWithMetric (g t) z) < 4 * r →
      (g u).riemannCurvatureNorm z ≤ K) :
    letI : PseudoEMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I (WithMetric (g t))
    CompleteSpace (WithMetric (g t)) := by
  refine hflow.completeSpace_withMetric_of_ricci_bound_on_balls hS hs ht hcomplete hr ?_
  intro p
  obtain ⟨K, hK⟩ := hbound p
  refine ⟨Module.finrank ℝ E * K, fun u hu z hz v ↦ ?_⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g u).toRiemannianMetric⟩
  have hnonneg : 0 ≤ (g u).inner z v v := by rw [← (g u).norm_sq]; positivity
  have h := (g u).abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm z v v
  rw [mul_assoc _ (Real.sqrt _), Real.mul_self_sqrt hnonneg] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hK u hu z hz) (Nat.cast_nonneg _)) hnonneg)

end TauCeti
