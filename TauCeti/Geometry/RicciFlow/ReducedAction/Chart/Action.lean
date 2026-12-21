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
almost everywhere to the curve velocity. An integral path in the chart target gives the
same identity using its interval-integrable coordinate velocity.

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

variable {g} [I.Boundaryless]

/-- For an integral path with interval-integrable velocity in one chart, the
quadratic action of its coordinates agrees with its intrinsic square-time reduced action. -/
theorem quadraticAction_eq_regularizedReducedAction_of_integral
    {a b T : ℝ} (hab : a ≤ b) (x₀ : M) {u w : ℝ → E}
    (hu : MapsTo u (Icc a b) (extChartAt I x₀).target)
    (hw : IntervalIntegrable w volume a b)
    (hprim : ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, w s) :
    quadraticAction
      (fun z ↦ (g (T - z.1 ^ 2)).toNondegenerateMetric.chartMetric x₀ z.2)
      (fun z ↦ 2 * z.1 ^ 2 * (g (T - z.1 ^ 2)).scalarCurvature ((extChartAt I x₀).symm z.2))
      u w a b =
      regularizedReducedAction I g T ((extChartAt I x₀).symm ∘ u) a b := by
  let e := extChartAt I x₀
  let γ := e.symm ∘ u
  have hsrc : MapsTo γ (Icc a b) e.source := fun t ht ↦ e.map_target (hu ht)
  have heq : EqOn (e ∘ γ) u (Icc a b) := fun t ht ↦ e.right_inv (hu ht)
  have hcomp (t : ℝ) (ht : t ∈ Icc a b) : (e ∘ γ) t = (e ∘ γ) a + ∫ s in a..t, w s := by
    rw [heq ht, heq (left_mem_Icc.mpr hab), hprim t ht]
  rw [regularizedReducedAction_eq_movingMetricAction]
  have heq' : EqOn (e ∘ γ) u (uIcc a b) := by simpa only [uIcc_of_le hab] using heq
  exact (quadraticAction_congr_position heq').symm.trans
    (quadraticAction_chartMetric_eq_movingMetricAction
      (g := fun s ↦ g (T - s ^ 2)) hab x₀ (fun s y ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature y)
      hsrc w hw hcomp)

end TauCeti.Manifold
