/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# Almost complex structures in two charts, on the whole overlap

Let `J` be an almost complex structure of finite regularity on a manifold `M`, read in extended
charts by `ContMDiffAlmostComplexStructure.inChart`. This file gives the forms of its regularity and
of its transformation law which are used along maps with values in a chart:

* `ContMDiffAlmostComplexStructure.continuous_inChart_comp`: the coordinate field is continuous
  along a continuous map with values in the chart target;
* `ContMDiffAlmostComplexStructure.continuous_inChart_coordChange_comp`: the coordinate field of a
  second chart is continuous along the change of charts of a map with values in the overlap;
* `ContMDiffAlmostComplexStructure.fderiv_extChartAt_comp_extChartAt_symm_comp_inChart`: on a
  boundaryless manifold, the derivative of the change of charts intertwines the two coordinate
  fields at every point of the overlap.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ContMDiffAlmostComplexStructure

variable {n : ℕ∞} (J : ContMDiffAlmostComplexStructure I n M)

/-- The coordinate field is continuous along a continuous map with values in the chart target. -/
theorem continuous_inChart_comp {X : Type*} [TopologicalSpace X] {x : M} {g : X → E}
    (hg : Continuous g) (h : ∀ t, g t ∈ (extChartAt I x).target) :
    Continuous fun t ↦ J.inChart x (g t) :=
  (J.contDiffOn_inChart x).continuousOn.comp_continuous hg h

/-- The coordinate field in the chart at `y` is continuous along the change of charts from the
chart at `x` of a continuous map with values in the chart overlap. -/
theorem continuous_inChart_coordChange_comp {X : Type*} [TopologicalSpace X] {x y : M}
    {g : X → E} (hg : Continuous g)
    (h : ∀ t, g t ∈ ((extChartAt I x).symm ≫ extChartAt I y).source) :
    Continuous fun t ↦ J.inChart y ((extChartAt I y ∘ (extChartAt I x).symm) (g t)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by exact_mod_cast le_top)
  exact J.continuous_inChart_comp
    ((contDiffOn_ext_coord_change (n := 1) y x).continuousOn.comp_continuous hg h)
    fun t ↦ (extChartAt I y).map_source (h t).2

/-- On a boundaryless manifold, at every point of the domain of the change of extended charts, its
derivative intertwines the chart-coordinate fields. This is the pointwise form of
`eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart` on the whole overlap. -/
theorem fderiv_extChartAt_comp_extChartAt_symm_comp_inChart [I.Boundaryless] {p q : M} {z : E}
    (hz : z ∈ ((extChartAt I p).symm ≫ extChartAt I q).source) :
    fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z ∘L J.inChart p z =
      J.inChart q ((extChartAt I q ∘ (extChartAt I p).symm) z) ∘L
        fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z := by
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hz
  have h := J.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart
    ((extChartAt I p).map_target hz.1) hz.2
  rw [(extChartAt I p).right_inv hz.1] at h
  exact h.self_of_nhds

end ContMDiffAlmostComplexStructure

end TauCeti
