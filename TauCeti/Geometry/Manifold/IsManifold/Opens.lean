/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Charts of an open subset as charts of the manifold

An open subset `U` of a `C^n` manifold `M` is a `C^n` manifold, whose atlas consists of the
restrictions of the charts of `M` (`TopologicalSpace.Opens.instChartedSpace`). Mathlib shows that
restricting a chart of the atlas of `M` to `U` gives a chart of the maximal atlas of `U`
(`StructureGroupoid.subtypeRestr_mem_maximalAtlas`). This file proves the converse direction: a
chart `e` of the maximal atlas of `U`, transported to `M` along the open embedding `U → M`
(`OpenPartialHomeomorph.lift_openEmbedding`), is a chart of the maximal atlas of `M`
(`OpenPartialHomeomorph.lift_openEmbedding_mem_maximalAtlas`). Both the transported chart and its
inverse are `C^n`, since near a point of `U` the transported chart is `e` read through the
inclusion, and its inverse is the inverse of `e` followed by the inclusion.

So a property required of all charts of the maximal atlas of `M`, such as the smooth positive
density of a measure in every chart, passes to the open subsets of `M`.
-/

public section

open Set TopologicalSpace
open scoped Manifold

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **Charts of an open subset are charts of the manifold.** A chart of the maximal `C^n` atlas of
an open subset `U` of `M`, transported to `M` along the inclusion, is a chart of the maximal `C^n`
atlas of `M`. -/
theorem lift_openEmbedding_mem_maximalAtlas {U : Opens M} {e : OpenPartialHomeomorph U H}
    (he : e ∈ IsManifold.maximalAtlas I n U) :
    e.lift_openEmbedding U.isOpen.isOpenEmbedding_subtypeVal ∈ IsManifold.maximalAtlas I n M := by
  set hU := U.isOpen.isOpenEmbedding_subtypeVal
  refine (e.lift_openEmbedding hU).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    -- Read through the inclusion of `U`, the transported chart is `e` itself.
    have he' : ContMDiffAt I I n e x :=
      (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)
    have h : ContMDiffAt I I n (fun y : U ↦ e.lift_openEmbedding hU y) x :=
      he'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ e.lift_openEmbedding_apply hU)
    exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt
  · rw [lift_openEmbedding_symm, lift_openEmbedding_target]
    exact contMDiff_subtypeVal.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)

end OpenPartialHomeomorph
