/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Chart-local simplex currents on Riemannian manifolds

A chart-contained native Riemannian Lipschitz simplex has Lipschitz coordinates. The local
coordinate current therefore has the almost-everywhere pullback formula and is independent of
the preferred chart containing the simplex image.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Manifold Set
open scoped Bundle ContDiff Manifold NNReal Simplicial Topology

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)]
  {n : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem locallyLipschitzOn_extChartAt (x : M) :
    LocallyLipschitzOn (extChartAt I x).source (extChartAt I x) := by
  intro q hq
  obtain ⟨r, hr, K, hK⟩ := TauCeti.Manifold.exists_lipschitzOnWith_extChartAt (I := I) q
  let e := extChartAt I x ∘ (extChartAt I q).symm
  have he : ContDiffAt ℝ 1 e (extChartAt I q q) :=
    contDiffAt_ext_coord_change_extChartAt
      (by simpa only [extChartAt_source] using hq) (mem_chart_source H q)
  obtain ⟨L, W, hW, hL⟩ := he.exists_lipschitzOnWith
  let V := (Metric.ball q r ∩ (extChartAt I q) ⁻¹' W) ∩ (extChartAt I q).source
  have hV : V ∈ 𝓝 q :=
    inter_mem (inter_mem (Metric.ball_mem_nhds q hr)
      ((continuousAt_extChartAt (I := I) q).preimage_mem_nhds hW))
      ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
  refine ⟨L * K, V, mem_nhdsWithin_of_mem_nhds hV, fun a ha b hb ↦ ?_⟩
  have hK' : LipschitzOnWith K (extChartAt I q) V := hK.mono fun _ hz ↦ hz.1.1
  have hmap : MapsTo (extChartAt I q) V W := fun _ hz ↦ hz.1.2
  have h := hL.comp hK' hmap ha hb
  simpa only [Function.comp_apply, e, (extChartAt I q).left_inv ha.2,
    (extChartAt I q).left_inv hb.2] using h

omit [FiniteDimensional ℝ E] in
/-- A native Riemannian Lipschitz simplex has a Lipschitz coordinate representative in every
preferred chart containing its image. -/
theorem exists_lipschitzOnWith_simplexInChart_of_riemannian
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) :
    ∃ K, LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n) := by
  have : CompactSpace (fullSimplex n) := isCompact_iff_compactSpace.1 (isCompact_fullSimplex n)
  have hcompact : IsCompact (range (simplexOnFull σ)) :=
    isCompact_range (simplexOnFull σ).continuous
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact
    ((locallyLipschitzOn_extChartAt (I := I) x).mono hx)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_simplexOnFull σ
  refine ⟨L * K, fun a ha b hb ↦ ?_⟩
  rw [simplexInChart_apply_of_mem _ _ ha, simplexInChart_apply_of_mem _ _ hb]
  have hbound := (hL.comp hK.lipschitzOnWith
    (fun z _ ↦ mem_range_self z)) (x := (⟨a, ha⟩ : fullSimplex n))
    (y := ⟨b, hb⟩) (mem_univ _) (mem_univ _)
  exact hbound

/-- The current of a chart-contained Riemannian Lipschitz simplex is independent of the preferred
chart. -/
theorem simplexChartCurrent_eq_of_riemannian_overlap
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x y : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (hy : range (simplexOnFull σ) ⊆ (extChartAt I y).source) :
    simplexChartCurrent (I := I) σ x hx = simplexChartCurrent (I := I) σ y hy := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_simplexInChart_of_riemannian hx
  exact simplexChartCurrent_eq_of_chart_overlap hx hy hK

end TauCeti.TopCat
