/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Ricci
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic

/-!
# Connected ancient κ-solutions

An ancient κ-solution is a complete Ricci flow up to a terminal time on a
connected manifold without boundary. It has bounded curvature on compact time intervals,
nonnegative curvature operator, positive scalar curvature and all-scale
noncollapse with one positive finite constant. Positive scalar curvature
in particular rules out a flat slice.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [LindelofSpace M]
  {g g' : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {T T' : ℝ} {κ κ' : ℝ≥0∞}

/-- A connected, boundaryless ancient solution on `(-∞, T]` with noncollapse constant `κ`. -/
structure IsAncientKappaSolution
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (T : ℝ) (κ : ℝ≥0∞) : Prop where
  /-- The metric family is an actual smooth Ricci flow up to time `T`. -/
  isRicciFlowOn : IsRicciFlowOn g (Iic T)
  /-- The carrier is connected, and in particular nonempty. -/
  connectedSpace : ConnectedSpace M
  /-- The carrier has no manifold boundary. -/
  boundaryless : BoundarylessManifold I M
  /-- Each ancient slice is metrically complete. -/
  completeSpace (t : ℝ) (ht : t ≤ T) :
    letI : EMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I _
    CompleteSpace (WithMetric (g t))
  /-- Every slice has nonnegative curvature operator. -/
  curvatureOperator_nonneg (t : ℝ) (ht : t ≤ T) (x : M) :
    (g t).HasNonnegativeCurvatureOperatorAt x
  /-- Scalar curvature is positive at every point on every slice. -/
  scalarCurvature_pos (t : ℝ) (ht : t ≤ T) (x : M) : 0 < (g t).scalarCurvature x
  /-- The curvature norm is uniformly bounded on every compact time slab. -/
  exists_riemannCurvatureNorm_le (a b : ℝ) (hb : b ≤ T) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M, (g t).riemannCurvatureNorm x ≤ C
  /-- The noncollapse constant is positive. -/
  kappa_pos : 0 < κ
  /-- The noncollapse constant is finite. -/
  kappa_lt_top : κ < ⊤
  /-- One constant controls the volume of every curvature-tested ball, at every scale. -/
  isKappaNoncollapsedOn : Manifold.IsKappaNoncollapsedOn g (Iic T) κ ⊤

namespace IsAncientKappaSolution

/-- In an ancient κ-solution, the full curvature norm is positive at every point of every slice
up to and including the terminal time. -/
theorem riemannCurvatureNorm_pos (hg : IsAncientKappaSolution g T κ)
    {t : ℝ} (ht : t ≤ T) (x : M) : 0 < (g t).riemannCurvatureNorm x :=
  (g t).riemannCurvatureNorm_pos_of_scalarCurvature_ne_zero (hg.scalarCurvature_pos t ht x).ne'

/-- Ending the same flow at an earlier time preserves its ancient κ-solution properties. -/
theorem mono_time (hg : IsAncientKappaSolution g T κ) (hT : T' ≤ T) :
    IsAncientKappaSolution g T' κ where
  isRicciFlowOn := hg.isRicciFlowOn.mono (Iic_subset_Iic.2 hT)
  connectedSpace := hg.connectedSpace
  boundaryless := hg.boundaryless
  completeSpace t ht := hg.completeSpace t (ht.trans hT)
  curvatureOperator_nonneg t ht := hg.curvatureOperator_nonneg t (ht.trans hT)
  scalarCurvature_pos t ht := hg.scalarCurvature_pos t (ht.trans hT)
  exists_riemannCurvatureNorm_le a b hb := hg.exists_riemannCurvatureNorm_le a b (hb.trans hT)
  kappa_pos := hg.kappa_pos
  kappa_lt_top := hg.kappa_lt_top
  isKappaNoncollapsedOn := hg.isKappaNoncollapsedOn.mono_domain (Iic_subset_Iic.2 hT)

/-- A smaller positive noncollapse constant also defines an ancient κ-solution. -/
theorem mono_kappa (hg : IsAncientKappaSolution g T κ) (hpos : 0 < κ') (hle : κ' ≤ κ) :
    IsAncientKappaSolution g T κ' where
  isRicciFlowOn := hg.isRicciFlowOn
  connectedSpace := hg.connectedSpace
  boundaryless := hg.boundaryless
  completeSpace := hg.completeSpace
  curvatureOperator_nonneg := hg.curvatureOperator_nonneg
  scalarCurvature_pos := hg.scalarCurvature_pos
  exists_riemannCurvatureNorm_le := hg.exists_riemannCurvatureNorm_le
  kappa_pos := hpos
  kappa_lt_top := hle.trans_lt hg.kappa_lt_top
  isKappaNoncollapsedOn := hg.isKappaNoncollapsedOn.mono_kappa hle

/-- The ancient solution depends only on the metric family up to its terminal time. -/
theorem congr (hg : IsAncientKappaSolution g T κ) (heq : EqOn g' g (Iic T)) :
    IsAncientKappaSolution g' T κ where
  isRicciFlowOn := hg.isRicciFlowOn.congr heq
  connectedSpace := hg.connectedSpace
  boundaryless := hg.boundaryless
  completeSpace t ht := by rw [heq ht]; exact hg.completeSpace t ht
  curvatureOperator_nonneg t ht := by rw [heq ht]; exact hg.curvatureOperator_nonneg t ht
  scalarCurvature_pos t ht := by rw [heq ht]; exact hg.scalarCurvature_pos t ht
  exists_riemannCurvatureNorm_le a b hb := by
    obtain ⟨C, hC⟩ := hg.exists_riemannCurvatureNorm_le a b hb
    refine ⟨C, fun t ht x ↦ ?_⟩
    rw [heq (ht.2.trans hb)]
    exact hC t ht x
  kappa_pos := hg.kappa_pos
  kappa_lt_top := hg.kappa_lt_top
  isKappaNoncollapsedOn := hg.isKappaNoncollapsedOn.congr heq.symm

end IsAncientKappaSolution

end TauCeti
