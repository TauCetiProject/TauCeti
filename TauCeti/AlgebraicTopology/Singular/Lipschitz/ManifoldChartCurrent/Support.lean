/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Riemannian
import TauCeti.Analysis.Distribution.Flat.Simplex.Pushforward

/-!
# Support of chart-local simplex currents

The current of a Lipschitz simplex contained in a preferred chart is supported in the image of the
simplex, which is compact. The coordinates of the simplex only have to be Lipschitz on the closed
parameter simplex.
-/

public section

open CategoryTheory MeasureTheory Set
open scoped ContDiff Manifold NNReal Simplicial

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The current of a chart-contained Lipschitz simplex is supported in the image of the
simplex. -/
theorem dsupport_simplexChartCurrent_subset
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M} {K : ℝ≥0}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    BundleTest.dsupport (simplexChartCurrent (I := I) σ x hx) ⊆ range (simplexOnFull σ) := by
  intro y hy
  by_contra hnot
  refine BundleTest.notMem_dsupport_iff.2
    ⟨_, (isCompact_range_simplexOnFull σ).isClosed.isOpen_compl, hnot, ?_⟩ hy
  refine BundleTest.isVanishingOn_iff.2 fun η hη ↦ ?_
  let c := (nonempty_simplexChartCutoff (I := I) hx).some
  rw [simplexChartCurrent_eq_with hx hK c, simplexChartCurrentWith_apply c hK]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hzero : η (simplexOnFull σ ⟨t, ht⟩) = 0 := by
    by_contra h
    exact hη (subset_closure h) (mem_range_self _)
  have hsource := hx (mem_range_self (⟨t, ht⟩ : fullSimplex n))
  rw [simplexInChart_apply_of_mem _ _ ht,
    TestForm.chartPullbackCLM_apply_of_mem _ _ _ _ _ _ ((extChartAt I x).map_source hsource),
    _root_.smul_apply, RoughForm.inChartAt_apply,
    (extChartAt I x).left_inv hsource, TestForm.formEquiv_apply_eq_zero_iff.mpr hzero]
  simp

/-- The current of a chart-contained Lipschitz simplex has compact support. -/
theorem isCompact_dsupport_simplexChartCurrent
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M} {K : ℝ≥0}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    IsCompact (BundleTest.dsupport (simplexChartCurrent (I := I) σ x hx)) :=
  (isCompact_range_simplexOnFull σ).of_isClosed_subset
    (BundleTest.isClosed_dsupport _) (dsupport_simplexChartCurrent_subset hx hK)

end TauCeti.TopCat
