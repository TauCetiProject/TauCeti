/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
public import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Christoffel coefficients of a square-time metric family

The spatial covariant derivatives in the chart index calculation use the Levi-Civita
connection at time `T - s²`. Here the first Christoffel argument is the direction of
differentiation and the second is the field being differentiated.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Set ContinuousLinearMap CovariantDerivative
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ) (T : ℝ) (x : M)

/-- The chart connection at backwards square time, with differentiating direction first. -/
def squareTimeChartConnection (z : ℝ × E) : E →L[ℝ] E →L[ℝ] E :=
  (christoffelMap (Module.finBasis ℝ E)
    ((g.metric (T - z.1 ^ 2)).leviCivitaConnection.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x).baseSet))
    ((extChartAt I x).symm z.2)).flip

/-- Evaluate the square-time Christoffel map with the differentiating direction first. -/
theorem squareTimeChartConnection_apply (z : ℝ × E) (u v : E) :
    g.squareTimeChartConnection T x z u v =
      christoffelMap (Module.finBasis ℝ E)
        ((g.metric (T - z.1 ^ 2)).leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x).baseSet))
        ((extChartAt I x).symm z.2) v u := (rfl)

/-- The square-time Christoffel coefficients are symmetric on the chart target. -/
theorem squareTimeChartConnection_comm {z : ℝ × E} (hz : z.2 ∈ (extChartAt I x).target)
    (u v : E) : g.squareTimeChartConnection T x z u v = g.squareTimeChartConnection T x z v u := by
  let : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [squareTimeChartConnection_apply, squareTimeChartConnection_apply]
  have htor := (g.metric (T - z.1 ^ 2)).isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  exact christoffelMap_comm htor
    (Module.finBasis ℝ E) _ ((extChartAt I x).map_target hz) _ _

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_squareTime_chartPoint {z : ℝ × E}
    (hz : z.2 ∈ (extChartAt I x).target) :
    ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × E ↦ (T - p.1 ^ 2, (extChartAt I x).symm p.2)) z := by
  have hinv := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hz).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz)
  have ht : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ (fun p : ℝ × E ↦ T - p.1 ^ 2) z :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ p.2) z := contDiffAt_snd
  exact ht.prodMk (hinv.comp z hs.contMDiffAt)

/-- The canonical square-time connection is jointly smooth on the open chart target. -/
theorem contDiffOn_squareTimeChartConnection :
    ContDiffOn ℝ ∞ (g.squareTimeChartConnection T x) (univ ×ˢ (extChartAt I x).target) := by
  intro z hz
  have h := (g.contMDiffAt_christoffelMap (Module.finBasis ℝ E) x
    (q := (T - z.1 ^ 2, (extChartAt I x).symm z.2)) ((extChartAt I x).map_target hz.2)).comp z
      (contMDiffAt_squareTime_chartPoint T x hz.2)
  have hf := contMDiffAt_iff_contDiffAt.mp h
  exact (((flipₗᵢ ℝ E E E).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt)
    |>.comp z hf).contDiffWithinAt

/-- Spatial metric compatibility for the square-time coefficient and its chart connection. -/
theorem spatialFDeriv_squareTimeChartMetric_apply {z : ℝ × E}
    (hz : z.2 ∈ (extChartAt I x).target) (u v w : E) :
    let G := fun p : ℝ × E ↦ (g.metric (T - p.1 ^ 2)).chartMetric x p.2
    let Γ := g.squareTimeChartConnection T x z
    spatialFDeriv (𝕜 := ℝ) G z.2 z.1 u v w =
      G z (Γ u v) w + G z v (Γ u w) := by
  let G := fun p : ℝ × E ↦ (g.metric (T - p.1 ^ 2)).chartMetric x p.2
  have hint : z.2 ∈ interior (range I) := by simp [I.range_eq_univ]
  have hjoint := g.contMDiffAt_chartMetric x (q := (T - z.1 ^ 2, z.2)) hz hint
  have hG : DifferentiableAt ℝ G z := by
    have ht : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ T - p.1 ^ 2) z := by fun_prop
    have hx : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ p.2) z := contDiffAt_snd
    have hd := ht.contMDiffAt.prodMk hx.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (hjoint.comp z hd)).differentiableAt (by simp)
  have hslice := (hasFDerivAt_timeSlice (𝕜 := ℝ) (F := G) (t := z.1) (x := z.2)
    (by simpa only [Prod.mk.eta] using hG)).fderiv
  have hcoord := (extChartAt I x).right_inv hz
  have hsrc := (extChartAt I x).map_target hz
  dsimp only
  rw [← hslice]
  have h := (g.metric (T - z.1 ^ 2)).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.fderiv_chartMetric_apply (Module.finBasis ℝ E) (by simp) hsrc
      (by simpa only [hcoord] using hint) u v w
  rw [hcoord] at h
  simpa only [G, squareTimeChartConnection_apply] using h

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
