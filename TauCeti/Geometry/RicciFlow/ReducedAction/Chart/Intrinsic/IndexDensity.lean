/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.ConnectionVariation
public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Curvature
public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.IndexDensity
public import TauCeti.Geometry.RicciFlow.ReducedAction.IndexTrace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

/-!
# Intrinsic index density in square-time coordinates

The chart index expression for the square-time action equals its intrinsic form
under the Ricci flow equation. The curvature term uses the last-slot antisymmetry
of the metric-lowered Riemann tensor, and the time term retains both covariant
derivatives of Ricci.

The comparison `quadraticActionChartIndexDensity_eq_reducedActionIndexDensity` is used
by the pointwise and integrated second-variation formulas in `Chart.Intrinsic.SecondVariation`.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ) (T : ℝ) (x : M)

/-- The index expression in a chart of a Ricci flow agrees with the intrinsic index density of
the installed slice metric. The potential on that slice is its scalar curvature multiplied by
the square-time weight. -/
theorem quadraticActionChartIndexDensity_eq_reducedActionIndexDensity {P : ℝ × E → ℝ}
    {s : ℝ} {k : E} (hk : k ∈ (extChartAt I x).target)
    (hg : ∀ y (a b : TangentSpace I y), g (T - s ^ 2, y) a b = inner ℝ a b)
    (hflow : ∀ (y : M) (a b : TangentSpace I y),
      HasDerivAt (fun r ↦ g (r, y) a b)
        (-2 * (g.metric (T - s ^ 2)).leviCivitaConnection.ricciTensor y a b) (T - s ^ 2))
    (hP : ContDiffAt ℝ 2 P (s, k))
    (heq : ∀ᶠ l in 𝓝 k, P (s, l) = 2 * s ^ 2 *
      (g.metric (T - s ^ 2)).leviCivitaConnection.scalarCurvature ((extChartAt I x).symm l))
    (u v w : E) :
    let y := (extChartAt I x).symm k
    let e := trivializationAt E (TangentSpace I) x
    quadraticActionChartIndexDensity (fun p ↦ (g.metric (T - p.1 ^ 2)).chartMetric x p.2) P
      (g.squareTimeChartConnection T x) (s, k) u v w =
      (g.metric (T - s ^ 2)).leviCivitaConnection.reducedActionIndexDensity s y
        (e.symm y u) (e.symm y v) (e.symm y w) := by
  let y := (extChartAt I x).symm k
  let e := trivializationAt E (TangentSpace I) x
  let cov := (g.metric (T - s ^ 2)).leviCivitaConnection
  let Γ := g.squareTimeChartConnection T x
  let F := cov.scalarCurvature ∘ (extChartAt I x).symm
  have hcov : cov.IsLeviCivitaConnection := g.isLeviCivitaConnection_of_apply_eq_inner
    (g.metric (T - s ^ 2)).isLeviCivitaConnection_leviCivitaConnection hg
  have hy : y ∈ e.baseSet := by
    simpa only [y, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I x).map_target hk
  have hmetric (a b : E) : (g.metric (T - s ^ 2)).chartMetric x k a b =
      inner ℝ (e.symm y a) (e.symm y b) := by
    rw [(g.metric (T - s ^ 2)).chartMetric_apply hk, metric_apply, hg]
  have hspace : (g.metric (T - s ^ 2)).chartMetric x k
      (fderiv ℝ Γ (s, k) (0, v) u v - fderiv ℝ Γ (s, k) (0, u) v v +
        Γ (s, k) v (Γ (s, k) u v) - Γ (s, k) u (Γ (s, k) v v)) u =
      -cov.riemannCurvatureTensor y (e.symm y v) (e.symm y u) (e.symm y u) (e.symm y v) := by
    rw [hmetric, g.symm_squareTimeChartConnection_eq_curvatureTensor T x hk v u v,
      ← riemannCurvatureTensor_apply]
    exact hcov.isMetricCompatible.riemannCurvatureTensor_antisymm_last cov y _ _ _ _
  have htime : (g.metric (T - s ^ 2)).chartMetric x k (timeFDeriv Γ s k v v) u =
      4 * s * cov.derivRicciTensor y (e.symm y u) (e.symm y v) (e.symm y v) -
        2 * s * cov.derivRicciTensor y (e.symm y v) (e.symm y v) (e.symm y u) := by
    have h := g.chartMetric_timeFDeriv_squareTimeChartConnection_of_ricciFlow T x hk hflow u v
    -- Keep the lifted vectors folded while exchanging the two symmetric Ricci slots.
    change _ = 4 * s * cov.derivRicciTensor y (e.symmL ℝ y v) (e.symmL ℝ y u) (e.symmL ℝ y v) -
      2 * s * cov.derivRicciTensor y (e.symmL ℝ y v) (e.symmL ℝ y v) (e.symmL ℝ y u) at h
    rw [hcov.isMetricCompatible.derivRicciTensor_comm hcov.torsion y
      (e.symmL ℝ y v) (e.symmL ℝ y u)] at h
    simpa only [e.symmL_apply (R := ℝ) hy] using h
  have hPd := hP.eventually_differentiableAt_timeSlice one_le_two
  have hDP := (hP.hasFDerivAt_fderiv le_rfl).differentiableAt.comp k
    ((differentiableAt_const (c := s)).prodMk differentiableAt_id)
  have hh := hPd.fderiv_fderiv_slice_apply_zero_mk_of_eventuallyEq_smul (f := F) hDP heq v v
  have hd := hPd.self_of_nhds.fderiv_apply_zero_mk_of_eventuallyEq_smul
    (f := F) heq (Γ (s, k) v v)
  have hpot := (congrArg₂ (· - ·) hh hd).trans (mul_sub _ _ _).symm
  have hhess := g.hessian_eq_fderiv_sub_squareTimeChartConnection T x hk hg
    (cov.contMDiff_scalarCurvature y) v v
  dsimp only at hhess
  -- Match the shared local names for the scalar slice and the connection coefficients.
  change _ = fderiv ℝ (fun l ↦ fderiv ℝ F l v) k v - fderiv ℝ F k (Γ (s, k) v v) at hhess
  rw [← hhess] at hpot
  simp only [quadraticActionChartIndexDensity_def, reducedActionIndexDensity_def,
    ModelWithCorners.hessianForm_apply]
  rw [map_sub, sub_apply]
  rw [timeFDeriv_apply] at htime
  rw [htime, hspace, hmetric]
  linear_combination hpot

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
