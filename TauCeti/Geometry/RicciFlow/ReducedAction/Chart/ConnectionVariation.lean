/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.SquareTimeConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Derivative
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.RicciFlow.ConnectionVariation

/-!
# Time derivative of the square-time chart connection

At a fixed chart point, the derivative of the Christoffel coefficients is the derivative of
the connection difference read in chart coordinates. The square-time change of variable
contributes the factor `-2 * s`.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Set ContinuousLinearMap CovariantDerivative
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ) (T : ℝ) (x : M)

/-- Lifting the coefficient velocity gives the tensorial Levi-Civita connection velocity at
the chart point. The two arguments of the difference tensor are field first, direction second. -/
theorem symmL_timeFDeriv_squareTimeChartConnection {s : ℝ} {k : E}
    (hk : k ∈ (extChartAt I x).target) (u v : E) :
    let y := (extChartAt I x).symm k
    let e := trivializationAt E (TangentSpace I) x
    let cov := fun t : ℝ ↦ (g.metric t).leviCivitaConnection
    let t := T - s ^ 2
    e.symmL ℝ y (timeFDeriv (g.squareTimeChartConnection T x) s k u v) =
      (-2 * s) • deriv (fun r ↦ (cov r).difference (cov t) y) t
        (e.symmL ℝ y v) (e.symmL ℝ y u) := by
  let y := (extChartAt I x).symm k
  let e := trivializationAt E (TangentSpace I) x
  let t := T - s ^ 2
  have hy : y ∈ e.baseSet := by
    simpa only [y, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I x).map_target hk
  have hraw := g.hasDerivAt_symmL_christoffelMap x (t := t) hy u v
  have hΓ := ((g.contDiffOn_squareTimeChartConnection T x) (s, k) ⟨mem_univ s, hk⟩).contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds ⟨mem_univ s, hk⟩)
  let lift : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] TangentSpace I y :=
    (e.symmL ℝ y).comp ((apply ℝ E v).comp (apply ℝ (E →L[ℝ] E) u))
  -- Cache the canonical operator norms before elaborating the lifted chain rule.
  let : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  have hdiff : DifferentiableAt ℝ (g.squareTimeChartConnection T x) (s, k) :=
    hΓ.differentiableAt (by simp)
  have h := hdiff.timeFDeriv_lift (F := g.squareTimeChartConnection T x) (k := k) (L := lift)
    (TauCeti.hasDerivAt_sub_sq T s) hraw
  refine h (Eventually.of_forall fun r ↦ ?_)
  exact congrArg (e.symmL ℝ y) (g.squareTimeChartConnection_apply T x (r, k) u v)

variable [T2Space M]

/-- The negative of this pairing enters the square-time index density. It pairs the time
derivative of the connection in the repeated variation direction with the time velocity. -/
theorem chartMetric_timeFDeriv_squareTimeChartConnection_of_ricciFlow {s : ℝ} {k : E}
    (hk : k ∈ (extChartAt I x).target)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun r ↦ g (r, y) u v)
        (-2 * (g.metric (T - s ^ 2)).leviCivitaConnection.ricciTensor y u v) (T - s ^ 2))
    (u v : E) :
    let y := (extChartAt I x).symm k
    let e := trivializationAt E (TangentSpace I) x
    let t := T - s ^ 2
    let cov := (g.metric t).leviCivitaConnection
    let U := e.symmL ℝ y u
    let V := e.symmL ℝ y v
    (g.metric t).chartMetric x k (timeFDeriv (g.squareTimeChartConnection T x) s k v v) u =
      4 * s * cov.derivRicciTensor y V U V - 2 * s * cov.derivRicciTensor y V V U := by
  let y := (extChartAt I x).symm k
  let e := trivializationAt E (TangentSpace I) x
  let t := T - s ^ 2
  let cov := fun r : ℝ ↦ (g.metric r).leviCivitaConnection
  let : ContMDiffCovariantDerivative (cov t) ∞ := inferInstanceAs
    (ContMDiffCovariantDerivative (g.metric t).leviCivitaConnection ∞)
  let U := e.symmL ℝ y u
  let V := e.symmL ℝ y v
  let D := deriv (fun r ↦ (cov r).difference (cov t) y) t V V
  have hy : y ∈ e.baseSet := by
    simpa only [y, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I x).map_target hk
  have hcov : ∀ᶠ r in 𝓝 t, (g.metric r).IsLeviCivitaConnection (cov r) :=
    Eventually.of_forall fun r ↦ (g.metric r).isLeviCivitaConnection_leviCivitaConnection
  have hRic : g (t, y) D U =
      -(cov t).derivRicciTensor y V U V - (cov t).derivRicciTensor y V U V +
        (cov t).derivRicciTensor y V V U :=
    g.apply_deriv_difference_eq_neg_derivRicciTensor_sub_add hcov hflow y V V U
  -- Fold the slice time, then lift the chart pairing to the native Ricci contraction.
  change (g.metric t).chartMetric x k (timeFDeriv (g.squareTimeChartConnection T x) s k v v) u = _
  rw [(g.metric t).chartMetric_apply hk, ← e.symmL_apply (R := ℝ) hy,
    ← e.symmL_apply (R := ℝ) hy]
  change g.metric t y (e.symmL ℝ y (timeFDeriv (g.squareTimeChartConnection T x) s k v v)) U = _
  rw [g.symmL_timeFDeriv_squareTimeChartConnection T x hk v v]
  change g.metric t y ((-2 * s) • D) U = _
  simp only [metric_apply, map_smul, smul_apply, smul_eq_mul, hRic]
  ring

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
