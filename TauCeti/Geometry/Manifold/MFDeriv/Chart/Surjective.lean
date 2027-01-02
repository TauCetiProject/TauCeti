/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Surjectivity of the differential in charts

For a map `f` from a `C¹` manifold without boundary to a normed space, the differential
`mvfderiv I f x` has the same range as the derivative of the coordinate expression
`f ∘ (extChartAt I a).symm` at `extChartAt I a x`, in any extended chart whose source contains `x`
(`TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source`). So the differential
is onto exactly when its reading in the chart is
(`TauCeti.surjective_mvfderiv_extChartAt_symm_iff`). The chart need not be centred at the point,
and `f` need not be differentiable.
-/

public section

open Function
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace TauCeti

/-- **Surjectivity of the differential, read in a chart.** For a point `z` of the target of the
extended chart at `a`, the differential of `f : M → F` at `(extChartAt I a).symm z` is onto exactly
when the derivative of the coordinate expression `f ∘ (extChartAt I a).symm` at `z` is. -/
theorem surjective_mvfderiv_extChartAt_symm_iff {f : M → F} {a : M} {z : E}
    (hz : z ∈ (extChartAt I a).target) :
    Surjective (mvfderiv I f ((extChartAt I a).symm z)) ↔
      Surjective (fderiv 𝕜 (f ∘ (extChartAt I a).symm) z) := by
  have h := range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source (f := f)
    ((extChartAt I a).map_target hz)
  rw [(extChartAt I a).right_inv hz] at h
  constructor <;> intro hs <;> refine LinearMap.range_eq_top.1 ?_
  · rw [← h]
    exact LinearMap.range_eq_top.2 hs
  · rw [h]
    exact LinearMap.range_eq_top.2 hs

end TauCeti
