/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.ChartAction

/-!
# The chart expression for the reduced action

On an ordered interval the quadratic chart action agrees with the intrinsic square-time
reduced action when the path lies in the chart source and the coordinate velocity lifts
almost everywhere to the curve velocity.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 7.2.
* The reduced-action developments in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

noncomputable section

open MeasureTheory Set
open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- On an ordered interval `a ≤ b` and for a path in the chart source, the chart action
agrees with the intrinsic square-time reduced action if the coordinate velocity lifts
almost everywhere to the curve velocity. -/
theorem quadraticAction_eq_regularizedReducedAction {a b T : ℝ} (hab : a ≤ b)
    (x : M) {γ : ℝ → M} (hγ : MapsTo γ (Icc a b) (extChartAt I x).source)
    {v : ℝ → E}
    (hv : ∀ᵐ s ∂volume.restrict (Icc a b),
      (trivializationAt E (TangentSpace I) x).symm (γ s) (v s) = curveVelocity I γ s) :
    quadraticAction
      (fun p ↦ (g (T - p.1 ^ 2)).toNondegenerateMetric.chartMetric x p.2)
      (fun p ↦ 2 * p.1 ^ 2 * (g (T - p.1 ^ 2)).scalarCurvature ((extChartAt I x).symm p.2))
      (extChartAt I x ∘ γ) v a b =
      regularizedReducedAction I g T γ a b := by
  rw [regularizedReducedAction_eq_movingMetricAction]
  exact quadraticAction_chartMetric_eq_movingMetricAction_of_ae_lift
    (g := fun s ↦ g (T - s ^ 2)) hab x (fun s y ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature y)
    hγ v hv

end TauCeti.Manifold
