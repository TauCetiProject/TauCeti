/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Translation.ParallelVectorField

/-!
# Composing a translation atlas with a linear map

Let `M` be a manifold modelled on `H`, and `h : H ≃ₜ H'` a homeomorphism. Composing all charts with
`h` gives an atlas of `M` modelled on `H'`. If `h` is a continuous linear equivalence `A` of normed
spaces and the transition maps of `M` are locally translations, then so are the new ones, because
`A (c + A⁻¹ x) = A c + x`. The straight lines of the two atlases are the same: a trajectory of the
parallel vector field of `w` for the first atlas is a trajectory of the parallel vector field of
`A w` for the second. For `M` the regular part of a translation surface and `A` a rotation, this is
the action of rotations on translation surfaces.

## Main definitions

* `TauCeti.chartedSpaceTransHomeomorph`: the atlas obtained by composing all charts with a
  homeomorphism.

## Main results

* `TauCeti.hasGroupoid_translationGroupoid_transHomeomorph`: the composition of a translation atlas
  with a continuous linear equivalence is a translation atlas.
* `TauCeti.transHomeomorph_mem_maximalAtlas_translationGroupoid`: the same for the charts of the
  maximal atlas.
* `TauCeti.mem_flowDomain_parallelVectorField_transHomeomorph_iff`,
  `TauCeti.flowOf_parallelVectorField_transHomeomorph`: the flow of `A w` for the new atlas is the
  flow of `w`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace TauCeti

section ChartedSpace

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M]

/-- The atlas of `M` obtained by composing all charts with a homeomorphism `h : H ≃ₜ H'` of the
model spaces. -/
@[instance_reducible]
def chartedSpaceTransHomeomorph (h : H ≃ₜ H') : ChartedSpace H' M where
  atlas := (fun e ↦ e.transHomeomorph h) '' atlas H M
  chartAt x := (chartAt H x).transHomeomorph h
  mem_chart_source x := mem_chart_source H x
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H x)

/-- The preferred charts of the composed atlas are the composed preferred charts. -/
theorem chartAt_chartedSpaceTransHomeomorph (h : H ≃ₜ H') (x : M) :
    letI := chartedSpaceTransHomeomorph M h
    chartAt H' x = (chartAt H x).transHomeomorph h := (rfl)

end ChartedSpace

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (A : E ≃L[ℝ] E')

section Atlas

variable [HasGroupoid M (translationGroupoid E)]

variable (M) in
/-- The composition of a translation atlas with a continuous linear equivalence is a translation
atlas. -/
theorem hasGroupoid_translationGroupoid_transHomeomorph :
    letI := chartedSpaceTransHomeomorph M A.toHomeomorph
    HasGroupoid M (translationGroupoid E') := by
  let := chartedSpaceTransHomeomorph M A.toHomeomorph
  refine ⟨?_⟩
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  refine mem_translationGroupoid_iff.2 fun x hx ↦ ?_
  have hx' : A.symm x ∈ (e.symm ≫ₕ e').source := by simpa using hx
  obtain ⟨c, hc⟩ := mem_translationGroupoid_iff.1
    (HasGroupoid.compatible (G := translationGroupoid E) he he') _ hx'
  refine ⟨A c, ?_⟩
  filter_upwards [A.symm.continuous.continuousAt.eventually hc] with y hy
  have := congrArg A hy
  simpa using this

/-- The composition of a chart of the maximal translation atlas with a continuous linear equivalence
is a chart of the maximal translation atlas of the composed atlas. -/
theorem transHomeomorph_mem_maximalAtlas_translationGroupoid {e : OpenPartialHomeomorph M E}
    (he : e ∈ (translationGroupoid E).maximalAtlas M) :
    letI := chartedSpaceTransHomeomorph M A.toHomeomorph
    e.transHomeomorph A.toHomeomorph ∈ (translationGroupoid E').maximalAtlas M := by
  let := chartedSpaceTransHomeomorph M A.toHomeomorph
  have := hasGroupoid_translationGroupoid_transHomeomorph M A
  refine mem_maximalAtlas_translationGroupoid_iff.2 fun y hy ↦ ?_
  obtain ⟨c, hc⟩ := mem_maximalAtlas_translationGroupoid_iff.1 he y hy
  refine ⟨A c, ?_⟩
  filter_upwards [hc] with z hz
  simp [chartAt_chartedSpaceTransHomeomorph, hz]

end Atlas

/-- The integral curves of the parallel vector field of `w` are the integral curves of the parallel
vector field of `A w` for the atlas composed with `A`. -/
theorem isMIntegralCurveOn_parallelVectorField_transHomeomorph_iff {γ : ℝ → M} {s : Set ℝ} {w : E} :
    letI := chartedSpaceTransHomeomorph M A.toHomeomorph
    IsMIntegralCurveOn γ (parallelVectorField (A w) : (x : M) → TangentSpace 𝓘(ℝ, E') x) s ↔
      IsMIntegralCurveOn γ (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) s := by
  let := chartedSpaceTransHomeomorph M A.toHomeomorph
  rw [isMIntegralCurveOn_parallelVectorField_iff, isMIntegralCurveOn_parallelVectorField_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (A.symm : E' →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt t h
    simpa [Function.comp_def, chartAt_chartedSpaceTransHomeomorph] using this
  · have := (A : E →L[ℝ] E').hasFDerivAt.comp_hasDerivWithinAt t h
    simpa [Function.comp_def, chartAt_chartedSpaceTransHomeomorph] using this

section Flow

variable [HasGroupoid M (translationGroupoid E)] [T2Space M] [CompleteSpace E] [CompleteSpace E']
  {w : E} {t : ℝ} {x : M}

/-- The trajectory of `x` for the parallel vector field of `A w` and the atlas composed with `A` is
defined at time `t` if and only if the trajectory for `w` is. -/
theorem mem_flowDomain_parallelVectorField_transHomeomorph_iff :
    letI := chartedSpaceTransHomeomorph M A.toHomeomorph
    (t, x) ∈ flowDomain (parallelVectorField (A w) : (x : M) → TangentSpace 𝓘(ℝ, E') x) ↔
      (t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) := by
  let := chartedSpaceTransHomeomorph M A.toHomeomorph
  have := hasGroupoid_translationGroupoid_transHomeomorph M A
  constructor <;> intro h
  · exact ((isMIntegralCurveOn_parallelVectorField_transHomeomorph_iff A).1
      ((isMIntegralCurveOn_flowOf (contMDiff_parallelVectorField M (A w) 1) x).mono
        (uIcc_subset_setOf_mem_flowDomain h))).mem_flowDomain_and_flowOf_eq
          (contMDiff_parallelVectorField M w 1) (flowOf_zero _ x) |>.1
  · exact ((isMIntegralCurveOn_parallelVectorField_transHomeomorph_iff A).2
      ((isMIntegralCurveOn_flowOf (contMDiff_parallelVectorField M w 1) x).mono
        (uIcc_subset_setOf_mem_flowDomain h))).mem_flowDomain_and_flowOf_eq
          (contMDiff_parallelVectorField M (A w) 1) (flowOf_zero _ x) |>.1

variable (w t x) in
/-- The flow of the parallel vector field of `A w` for the atlas composed with `A` is the flow of
the parallel vector field of `w`. -/
theorem flowOf_parallelVectorField_transHomeomorph :
    letI := chartedSpaceTransHomeomorph M A.toHomeomorph
    flowOf (parallelVectorField (A w) : (x : M) → TangentSpace 𝓘(ℝ, E') x) t x =
      flowOf (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) t x := by
  let := chartedSpaceTransHomeomorph M A.toHomeomorph
  have := hasGroupoid_translationGroupoid_transHomeomorph M A
  by_cases h : (t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x)
  · exact ((isMIntegralCurveOn_parallelVectorField_transHomeomorph_iff A).2
      ((isMIntegralCurveOn_flowOf (contMDiff_parallelVectorField M w 1) x).mono
        (uIcc_subset_setOf_mem_flowDomain h))).mem_flowDomain_and_flowOf_eq
          (contMDiff_parallelVectorField M (A w) 1) (flowOf_zero _ x) |>.2
  · rw [flowOf_of_notMem h,
      flowOf_of_notMem (mt (mem_flowDomain_parallelVectorField_transHomeomorph_iff A).1 h)]

end Flow

end TauCeti
