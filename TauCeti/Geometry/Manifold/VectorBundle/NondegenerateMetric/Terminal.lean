/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Terminal
import TauCeti.Analysis.Calculus.IteratedFDeriv.PointwiseConvergence

/-!
# Smooth limits of nondegenerate metric coefficients

Compact-local Lipschitz bounds in time on each spatial derivative of a chart metric
construct a smooth limit of its bilinear coefficients at a terminal time. Eventual
quadratic lower bounds, including ones specific to a single point and vector, pass to
the limit. This does not assert nondegeneracy of the limiting field.

## References

* John Morgan and Gang Tian, *Ricci Flow and the Poincaré Conjecture*,
  Clay Mathematics Monographs 3, 2007.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Filter Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical operator norm on continuous real linear functionals. -/
local instance instNormedAddCommGroupDualTerminal : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The normed space structure associated to the operator norm on real linear functionals. -/
local instance instNormedSpaceDualTerminal : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
/-- The iterated operator norm on continuous real bilinear forms. -/
local instance instNormedAddCommGroupBilinTerminal : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The normed space structure associated to the operator norm on continuous bilinear forms. -/
local instance instNormedSpaceBilinTerminal : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Compact-local time-Lipschitz bounds on spatial derivatives construct a smooth limiting
bilinear field in a chart. For each point and vector, an eventual quadratic lower bound
passes to the limit. -/
theorem exists_contDiffOn_of_lipschitzOnWith_iteratedFDeriv_chartMetric
    {r : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M) ∞}
    {a T : ℝ} (haT : a < T) (x : M)
    (hjets : ∀ q : ℕ, ∀ K : Set E, IsCompact K → K ⊆ (extChartAt I x).target →
      ∃ L : ℝ≥0, ∀ z ∈ K, LipschitzOnWith L
        (fun t ↦ iteratedFDeriv ℝ q ((r t).chartMetric x) z) (Ico a T)) :
    ∃ m : E → E →L[ℝ] E →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ m (extChartAt I x).target ∧
      (∀ z ∈ (extChartAt I x).target, ∀ (v : E) (c : ℝ),
        (∀ᶠ t in 𝓝[<] T, c * ‖v‖ ^ 2 ≤ (r t).chartMetric x z v v) →
        c * ‖v‖ ^ 2 ≤ m z v v) ∧
      ∀ q : ℕ, ∀ K : Set E, IsCompact K → K ⊆ (extChartAt I x).target →
        TendstoUniformlyOn
          (fun t z ↦ iteratedFDeriv ℝ q ((r t).chartMetric x) z)
          (iteratedFDeriv ℝ q m) (𝓝[<] T) K := by
  let f := fun t ↦ (r t).chartMetric x
  have hOpen := isOpen_extChartAt_target (I := I) x
  obtain ⟨m, hm, hlim⟩ := hOpen.exists_contDiffOn_of_lipschitzOnWith_iteratedFDeriv haT f
    (fun t _ ↦ (r t).contDiffOn_chartMetric x) hjets
  refine ⟨m, hm, ?_, fun q K hK hKU ↦ (hlim q K hK hKU).2⟩
  intro z hz v c hlower
  have hp := (hlim 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at
    (mem_singleton z)
  have hval : Tendsto (fun t ↦ f t z) (𝓝[<] T) (𝓝 (m z)) :=
    Filter.Tendsto.of_iteratedFDeriv_zero hp
  have hv : Tendsto (fun t ↦ f t z v v) (𝓝[<] T) (𝓝 (m z v v)) :=
    (hval.eval_const v).eval_const v
  exact ge_of_tendsto hv hlower

end TauCeti.Manifold.ContMDiffNondegenerateMetric
