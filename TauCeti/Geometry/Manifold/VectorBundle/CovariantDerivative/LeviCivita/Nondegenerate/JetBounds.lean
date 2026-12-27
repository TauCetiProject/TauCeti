/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.JetBounds

/-!
# Derivative bounds for Levi-Civita coefficients in coordinates

Uniform ellipticity and metric-derivative bounds give quantitative control of the actual
Levi-Civita connection in a chart, through the native Christoffel map.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 3–4.
* The Ricci-flow coordinate estimates in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normed additive group of continuous bilinear forms. -/
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- The real normed space of continuous bilinear forms. -/
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- A uniform positive lower bound and metric jets through order `q + 1` control
the derivatives through order `q` of the actual chart Levi-Civita coefficients.
The bound is uniform in the manifold metric, chart, and evaluation point. -/
theorem exists_norm_iteratedFDeriv_leviCivita_christoffelMap_le
    (q : ℕ) {a A : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (g : ContMDiffNondegenerateMetric (I := I) (M := M))
      (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
      (x₀ : M) {z : E} (ι : Type*) [Fintype ι] (b : Basis ι ℝ E),
      g.IsLeviCivitaConnection cov → z ∈ (extChartAt I x₀).target →
      (∀ v, a * ‖v‖ ^ 2 ≤ g.chartMetric x₀ z v v) →
      (∀ j ≤ q + 1, ‖iteratedFDeriv ℝ j (g.chartMetric x₀) z‖ ≤ A) →
      ∀ j ≤ q, ∀ u v : E,
        ‖iteratedFDeriv ℝ j (fun y ↦ christoffelMap b (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
          ((extChartAt I x₀).symm y) v u) z‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_christoffelSecondKind_le
    (E := E) q (A := A) ha
  refine ⟨C, hC, ?_⟩
  intro g cov x₀ z ι _ b hcov hz hEll hJets j hj u v
  let e := extChartAt I x₀
  have hU : IsOpen e.target := isOpen_extChartAt_target x₀
  have hEq : (fun y ↦ christoffelMap b (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) (e.symm y) v u) =ᶠ[𝓝 z]
      fun y ↦ christoffelSecondKind (g.chartMetric x₀) y u v := by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [hcov.christoffelMap_extChartAt_symm_eq (by simp) x₀ hy b, ContinuousLinearMap.flip_apply]
  rw [(hEq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  have hG := (g.contDiffOn_chartMetric x₀).contDiffAt (hU.mem_nhds hz)
  exact hbound _ (hG.of_le (by exact_mod_cast le_top)) hEll hJets j hj u v

end TauCeti.Manifold.ContMDiffNondegenerateMetric
