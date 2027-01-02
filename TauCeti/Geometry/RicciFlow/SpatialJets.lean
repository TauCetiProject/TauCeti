/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet.TwoJet
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.RicciFlow.Equation
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.TimeSlice
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates

/-!
# Spatial derivatives of the Ricci-flow equation

At interior times and interior points of a fixed chart target, the time derivative of each
spatial metric jet is the corresponding spatial derivative of `-2` times the Ricci two-jet
expression. The chart and basis stay fixed as the metric evolves.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincare Conjecture*, Proposition 5.14.
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold Matrix.Norms.Elementwise Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- The time derivative of the `m`-th spatial derivative of the metric's matrix in the
chart anchored at `a` is the `m`-th spatial derivative of `-2` times the Ricci tensor's two-jet
formula in that chart. The interior coordinate `z` need not be the image of the anchor. -/
theorem IsRicciFlowOn.hasDerivAt_iteratedFDeriv_chartMetric {J : Set ℝ}
    (hr : IsRicciFlowOn r J) (a : M) (b : Module.Basis ι ℝ E)
    {t : ℝ} (ht : t ∈ interior J) {z : E} (hz : z ∈ interior (extChartAt I a).target) (m : ℕ) :
    let G := fun q x ↦ LinearMap.toMatrix₂Aux ℝ b b
      ((r q).toNondegenerateMetric.chartMetric a x).toBilinForm
    let V := fun x ↦ Matrix.of fun i j ↦ -2 * Manifold.ricciOfJet
      (Manifold.coordinateMetricJet b (G t) x) i j
    HasDerivAt (fun q ↦ iteratedFDeriv ℝ m (G q) z) (iteratedFDeriv ℝ m V z) t := by
  intro G V
  have hchart := hr.isSmoothMetricFamilyOn.contDiffOn_chartMetric a
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (J ×ˢ (extChartAt I a).target) := by
    refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
    simpa only [G, LinearMap.toMatrix₂Aux_apply, ContinuousLinearMap.toBilinForm_apply] using
      (hchart.clm_apply (contDiffOn_const (c := b i))).clm_apply (contDiffOn_const (c := b j))
  have hlocal := hG.contDiffAt (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht)
    (mem_interior_iff_mem_nhds.mp hz))
  refine ContDiffAt.hasDerivAt_iteratedFDeriv_timeSlice (f := fun p : ℝ × E ↦ G p.1 p.2)
    (hlocal.of_le (by simp)) ?_
  filter_upwards [isOpen_interior.mem_nhds hz] with x hx
  refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
  let y := (extChartAt I a).symm x
  have ha : y ∈ (extChartAt I a).source := (extChartAt I a).map_target (interior_subset hx)
  have hxy : extChartAt I a y = x := (extChartAt I a).right_inv (interior_subset hx)
  have hint : extChartAt I a y ∈ interior (range I) := by
    rw [hxy]
    exact interior_mono (extChartAt_target_subset_range a) hx
  have hbase : y ∈ (trivializationAt E (TangentSpace I) a).baseSet := by simpa using ha
  let d := (trivializationAt E (TangentSpace I) a).basisAt b hbase
  have hvel := (hr.isRicciFlowAt ht).hasDerivAt y (d i) (d j)
  have hRic := (r t).ricciTensor_basisAt_eq_ricciOfJet (x₀ := a) b ha hint i j
  dsimp only at hRic
  dsimp only [d] at hvel
  rw [hRic] at hvel
  rw [← hxy]
  simp only [G, V, Matrix.of_apply, LinearMap.toMatrix₂Aux_apply,
    ContinuousLinearMap.toBilinForm_apply,
    Manifold.ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply_basis _ b ha,
    (trivializationAt E (TangentSpace I) a).localFrame_apply_of_mem_baseSet b hbase,
    ContMDiffRiemannianMetric.toNondegenerateMetric_eq_inner]
  exact hvel

end TauCeti
