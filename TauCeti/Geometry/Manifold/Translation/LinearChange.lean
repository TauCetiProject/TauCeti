/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
public import TauCeti.Geometry.Manifold.Translation.ParallelVectorField

/-!
# Composing a translation atlas with a linear map

Let `M` be a manifold modelled on `H`, and `h : H ≃ₜ H'` a homeomorphism. Composing all charts with
`h` gives an atlas of `M` modelled on `H'` (`Homeomorph.chartedSpaceComp`). If `h` is a continuous
linear equivalence `A` of normed spaces and the transition maps of `M` are locally translations,
then so are the new ones, because `A (c + A⁻¹ x) = A c + x`. The straight lines of the two atlases
are the same: a trajectory of the parallel vector field of `w` for the first atlas is a trajectory
of the parallel vector field of `A w` for the second. For `M` the regular part of a translation
surface and `A` a rotation, this is the action of rotations on translation surfaces.

## Main results

* `TauCeti.hasGroupoid_translationGroupoid_chartedSpaceComp`: the composition of a translation atlas
  with a continuous linear equivalence is a translation atlas.
* `TauCeti.transHomeomorph_mem_maximalAtlas_translationGroupoid`: the same for the charts of the
  maximal atlas.
* `TauCeti.mem_flowDomain_parallelVectorField_chartedSpaceComp_iff`,
  `TauCeti.flowOf_parallelVectorField_chartedSpaceComp`: the flow of `A w` for the new atlas is the
  flow of `w`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (A : E ≃L[ℝ] E')

section Atlas

variable [HasGroupoid M (translationGroupoid E)]

variable (M) in
/-- The composition of a translation atlas with a continuous linear equivalence is a translation
atlas. -/
theorem hasGroupoid_translationGroupoid_chartedSpaceComp :
    letI := A.toHomeomorph.chartedSpaceComp M
    HasGroupoid M (translationGroupoid E') := by
  let := A.toHomeomorph.chartedSpaceComp M
  refine ⟨?_⟩
  rw [Homeomorph.atlas_chartedSpaceComp]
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
    letI := A.toHomeomorph.chartedSpaceComp M
    e.transHomeomorph A.toHomeomorph ∈ (translationGroupoid E').maximalAtlas M := by
  let := A.toHomeomorph.chartedSpaceComp M
  have := hasGroupoid_translationGroupoid_chartedSpaceComp M A
  refine mem_maximalAtlas_translationGroupoid_iff.2 fun y hy ↦ ?_
  obtain ⟨c, hc⟩ := mem_maximalAtlas_translationGroupoid_iff.1 he y hy
  refine ⟨A c, ?_⟩
  filter_upwards [hc] with z hz
  simp [Homeomorph.chartAt_chartedSpaceComp, hz]

end Atlas

/-- The integral curves of the parallel vector field of `w` are the integral curves of the parallel
vector field of `A w` for the atlas composed with `A`. -/
theorem isMIntegralCurveOn_parallelVectorField_chartedSpaceComp_iff {γ : ℝ → M} {s : Set ℝ}
    {w : E} :
    letI := A.toHomeomorph.chartedSpaceComp M
    IsMIntegralCurveOn γ (parallelVectorField (A w) : (x : M) → TangentSpace 𝓘(ℝ, E') x) s ↔
      IsMIntegralCurveOn γ (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) s := by
  let := A.toHomeomorph.chartedSpaceComp M
  rw [isMIntegralCurveOn_parallelVectorField_iff, isMIntegralCurveOn_parallelVectorField_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (A.symm : E' →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt t h
    simpa [Function.comp_def, Homeomorph.chartAt_chartedSpaceComp] using this
  · have := (A : E →L[ℝ] E').hasFDerivAt.comp_hasDerivWithinAt t h
    simpa [Function.comp_def, Homeomorph.chartAt_chartedSpaceComp] using this

section Flow

/-- If the integral curves of the field `v` are integral curves of the `C¹` field `v'`, for possibly
different atlases of `M`, then the flow of `v'` extends the flow of `v`. -/
private theorem mem_flowDomain_and_flowOf_eq_of_forall_isMIntegralCurveOn [T2Space M]
    {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {_ : ChartedSpace F M} {_ : ChartedSpace F' M} [IsManifold 𝓘(ℝ, F') 1 M]
    {v : (x : M) → TangentSpace 𝓘(ℝ, F) x} {v' : (x : M) → TangentSpace 𝓘(ℝ, F') x}
    (hv' : ContMDiff 𝓘(ℝ, F') 𝓘(ℝ, F').tangent 1
      (fun x ↦ (⟨x, v' x⟩ : TangentBundle 𝓘(ℝ, F') M)))
    (h : ∀ (γ : ℝ → M) (s : Set ℝ), IsMIntegralCurveOn γ v s → IsMIntegralCurveOn γ v' s)
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain v) :
    (t, x) ∈ flowDomain v' ∧ flowOf v' t x = flowOf v t x := by
  obtain ⟨γ, a, b, hγ, hx, h0, hab, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.1 ht)
  have hγ' := h γ _ hγ
  refine ⟨mem_flowDomain.2 (hγ'.subset_maximalIntegralCurveInterval h0 hx hab), ?_⟩
  rw [flowOf_apply, flowOf_apply, heq]
  exact hγ'.eqOn_maximalIntegralCurve (fun _ _ ↦ hv' _) h0 hx hab

variable [HasGroupoid M (translationGroupoid E)] [T2Space M] {w : E} {t : ℝ} {x : M}

/-- The trajectory of `x` for the parallel vector field of `A w` and the atlas composed with `A` is
defined at time `t` if and only if the trajectory for `w` is. -/
theorem mem_flowDomain_parallelVectorField_chartedSpaceComp_iff :
    letI := A.toHomeomorph.chartedSpaceComp M
    (t, x) ∈ flowDomain (parallelVectorField (A w) : (x : M) → TangentSpace 𝓘(ℝ, E') x) ↔
      (t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) := by
  let := A.toHomeomorph.chartedSpaceComp M
  have := hasGroupoid_translationGroupoid_chartedSpaceComp M A
  exact ⟨fun h ↦ (mem_flowDomain_and_flowOf_eq_of_forall_isMIntegralCurveOn
      (contMDiff_parallelVectorField M w 1)
      (fun _ _ ↦ (isMIntegralCurveOn_parallelVectorField_chartedSpaceComp_iff A).1) h).1,
    fun h ↦ (mem_flowDomain_and_flowOf_eq_of_forall_isMIntegralCurveOn
      (contMDiff_parallelVectorField M (A w) 1)
      (fun _ _ ↦ (isMIntegralCurveOn_parallelVectorField_chartedSpaceComp_iff A).2) h).1⟩

variable (w t x) in
/-- The flow of the parallel vector field of `A w` for the atlas composed with `A` is the flow of
the parallel vector field of `w`. -/
theorem flowOf_parallelVectorField_chartedSpaceComp :
    letI := A.toHomeomorph.chartedSpaceComp M
    flowOf (parallelVectorField (A w) : (x : M) → TangentSpace 𝓘(ℝ, E') x) t x =
      flowOf (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) t x := by
  let := A.toHomeomorph.chartedSpaceComp M
  have := hasGroupoid_translationGroupoid_chartedSpaceComp M A
  by_cases h : (t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x)
  · exact (mem_flowDomain_and_flowOf_eq_of_forall_isMIntegralCurveOn
      (contMDiff_parallelVectorField M (A w) 1)
      (fun _ _ ↦ (isMIntegralCurveOn_parallelVectorField_chartedSpaceComp_iff A).2) h).2
  · rw [flowOf_of_notMem h,
      flowOf_of_notMem (mt (mem_flowDomain_parallelVectorField_chartedSpaceComp_iff A).1 h)]

end Flow

end TauCeti
