/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.EMetricSpace.Lipschitz.Compact

/-!
# Chart-local simplex currents on Riemannian manifolds

A chart-contained native Riemannian Lipschitz simplex has Lipschitz coordinates, for any model
with corners, including at boundary and corner points. On a boundaryless manifold, the local
coordinate current therefore has the almost-everywhere pullback formula and is independent of
the preferred chart containing the simplex image. The distance of the manifold is its extended
Riemannian distance, so the manifold need not be connected.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Manifold Set
open scoped Bundle ContDiff Manifold NNReal Simplicial Topology

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)]
  {n : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A native Riemannian Lipschitz simplex has a Lipschitz coordinate representative in every
preferred chart containing its image. -/
theorem exists_lipschitzOnWith_simplexInChart_of_riemannian
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) :
    ∃ K, LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n) := by
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact_isPreconnected
    ((TauCeti.Manifold.locallyLipschitzOn_extChartAt (I := I) x).mono hx)
    (isCompact_range_simplexOnFull σ) (isPreconnected_range_simplexOnFull σ)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_simplexOnFull σ
  refine ⟨L * K, fun a ha b hb ↦ ?_⟩
  rw [simplexInChart_apply_of_mem _ _ ha, simplexInChart_apply_of_mem _ _ hb]
  have hbound := (hL.comp hK.lipschitzOnWith
    (fun z _ ↦ mem_range_self z)) (x := (⟨a, ha⟩ : fullSimplex n))
    (y := ⟨b, hb⟩) (mem_univ _) (mem_univ _)
  exact hbound

/-- On a boundaryless Riemannian manifold, the current of a chart-contained Riemannian Lipschitz
simplex is independent of the preferred chart. -/
theorem simplexChartCurrent_eq_of_riemannian_overlap [T2Space M]
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x y : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (hy : range (simplexOnFull σ) ⊆ (extChartAt I y).source) :
    simplexChartCurrent (I := I) σ x hx = simplexChartCurrent (I := I) σ y hy := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_simplexInChart_of_riemannian hx
  exact simplexChartCurrent_eq_of_chart_overlap hx hy hK

end TauCeti.TopCat
