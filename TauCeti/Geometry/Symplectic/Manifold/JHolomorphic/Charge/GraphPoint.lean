/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
import TauCeti.Geometry.Manifold.ExtChartAt.HausdorffMeasure
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.PointMultiplicity

/-!
# The support of a positive cohomology assignment is a Lipschitz graph near a dense set of points

Let `(Y, J)` be an almost complex four-manifold without boundary, and let `Z ⊆ Y` be a closed set of
locally finite two-dimensional Hausdorff measure carrying a positive cohomology assignment
(`TauCeti.PositiveCohomologyAssignment`). In Taubes's reconstruction of a pseudoholomorphic curve
from the large-parameter limits of Seiberg–Witten solutions, this is all that is known about the
limit `Z` of the zero sets. This file shows that arbitrarily close to each point `y` of `Z` there
are points of `Z` near which `Z` is the graph of a Lipschitz function of one complex variable,
assuming finite Hausdorff measure only near `y`.

Near `y`, choose a point `y₁` of `Z` at which the multiplicity
(`TauCeti.PositiveCohomologyAssignment.pointMultiplicity`) is minimal. Finiteness of Hausdorff
measure carries over from the chart at `y` to the chart at `y₁`
(`TauCeti.exists_mem_nhds_hausdorffMeasure_extChartAt_image_inter_ne_top`), so `Z` is a Lipschitz
graph near `y₁`, by
`TauCeti.PositiveCohomologyAssignment.exists_lipschitzOnWith_of_eventually_le_pointMultiplicity`.

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_mem_exists_lipschitzOnWith_eventually_mem_iff`: in
  every neighbourhood of a point of `Z` there is a point `y₁ ∈ Z` near which `Z` is the graph of a
  Lipschitz function, in affine coordinates of the chart at `y₁` which are complex for `J` at `y₁`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} {y : Y}

namespace PositiveCohomologyAssignment

/-- **The support of a positive cohomology assignment is a Lipschitz graph near points close to
every point.** Let `(Y, J)` be an almost complex four-manifold without boundary, let the closed set
`Z ⊆ Y` carry a positive cohomology assignment, and let `y ∈ Z` be a point near which `Z` has finite
two-dimensional Hausdorff measure, in a chart. Then every neighbourhood `N` of `y` contains a point
`y₁ ∈ Z` near which `Z` is the graph `{b = F a}` of a function `F : ℂ → ℂ` which is Lipschitz on a
neighbourhood `t` of `0`, with `F 0 = 0`, in affine coordinates `(a, b) ↦ x₁ + P (a, b)` of the
chart at `y₁`. Here `x₁` is the image of `y₁` in the chart, and `P` is complex linear for `J` at
`y₁`. -/
theorem exists_mem_exists_lipschitzOnWith_eventually_mem_iff [MeasurableSpace E] [BorelSpace E]
    (A : PositiveCohomologyAssignment J Z) (hE : finrank ℝ E = 4) (hZc : IsClosed Z)
    (hy : y ∈ Z) {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    {N : Set Y} (hN : N ∈ 𝓝 y) :
    ∃ y₁ ∈ Z ∩ N, ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (F : ℂ → ℂ) (t : Set ℂ) (L : ℝ≥0),
      (∀ p, J.inChart y₁ (extChartAt I y₁ y₁) (P p) = P (Complex.I • p)) ∧ t ∈ 𝓝 0 ∧
      LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        (extChartAt I y₁).symm (extChartAt I y₁ y₁ + P p) ∈ Z ↔ p.2 = F p.1 := by
  -- A point `y₁` of `Z` near `y` of minimal multiplicity.
  set O := interior N ∩ interior U ∩ (chartAt H y).source
  have hO : IsOpen O := (isOpen_interior.inter isOpen_interior).inter (chartAt H y).open_source
  obtain ⟨y₁, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ Z ∩ O) A.pointMultiplicity
    ⟨y, hy, ⟨mem_interior_iff_mem_nhds.2 hN, mem_interior_iff_mem_nhds.2 hU⟩, mem_chart_source H y⟩
  obtain ⟨hy₁Z, hy₁O⟩ := hmin.1
  obtain ⟨U₁, hU₁, hZ₁⟩ := exists_mem_nhds_hausdorffMeasure_extChartAt_image_inter_ne_top
    (mem_interior_iff_mem_nhds.1 hy₁O.1.2) hy₁O.2 (mem_chart_source H y₁) zero_le_two hZ
  refine ⟨y₁, ⟨hy₁Z, interior_subset hy₁O.1.1⟩,
    A.exists_lipschitzOnWith_of_eventually_le_pointMultiplicity hE hZc hU₁ hZ₁ hy₁Z ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hy₁O), self_mem_nhdsWithin]
    with x hxO hxZ
  exact hmin.le ⟨hxZ, hxO⟩

end PositiveCohomologyAssignment

end TauCeti
