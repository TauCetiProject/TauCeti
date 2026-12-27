/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
public import TauCeti.Geometry.Manifold.Translation.ParallelVectorField
import TauCeti.Geometry.Manifold.Flow.Related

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

* `ContinuousLinearEquiv.hasGroupoid_translationGroupoid_chartedSpaceComp`: the composition of a
  translation atlas with a continuous linear equivalence is a translation atlas.
* `ContinuousLinearEquiv.transHomeomorph_mem_maximalAtlas_translationGroupoid`: the same for the
  charts of the maximal atlas.
* `ContinuousLinearEquiv.hasMFDerivAt_id_chartedSpaceComp`: the identity of `M`, from the first
  atlas to the second, has the derivative `A`.
* `ContinuousLinearEquiv.mem_flowDomain_parallelVectorField_chartedSpaceComp_iff`,
  `ContinuousLinearEquiv.flowOf_parallelVectorField_chartedSpaceComp`: the flow of `A w` for the new
  atlas is the flow of `w`.
-/

public section

noncomputable section

open Set Filter Topology TauCeti
open scoped Manifold

namespace ContinuousLinearEquiv

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] (A : E ≃L[ℝ] E') {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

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
  have := A.hasGroupoid_translationGroupoid_chartedSpaceComp M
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

section Derivative

variable (x : M)

/-- The derivative of the identity of `M`, from the original atlas to the atlas composed with `A`,
is `A`. -/
theorem hasMFDerivAt_id_chartedSpaceComp :
    letI := A.toHomeomorph.chartedSpaceComp M
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (id : M → M) x (A : E →L[ℝ] E') := by
  let := A.toHomeomorph.chartedSpaceComp M
  refine ⟨continuousAt_id, ?_⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ]
  refine A.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [chart_target_mem_nhds E x] with z hz
  simp [Homeomorph.chartAt_chartedSpaceComp, hz]

/-- The derivative of the identity of `M`, from the atlas composed with `A` to the original atlas,
is the inverse of `A`. -/
theorem hasMFDerivAt_id_chartedSpaceComp_symm :
    letI := A.toHomeomorph.chartedSpaceComp M
    HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E) (id : M → M) x (A.symm : E' →L[ℝ] E) := by
  let := A.toHomeomorph.chartedSpaceComp M
  refine ⟨continuousAt_id, ?_⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ]
  refine A.symm.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [chart_target_mem_nhds E' x] with z hz
  rw [Homeomorph.chartAt_chartedSpaceComp] at hz
  simp_all [Homeomorph.chartAt_chartedSpaceComp]

end Derivative

section Flow

variable {w : E} {t : ℝ} {x : M}

/-- The trajectory of `x` for the parallel vector field of `A w` and the atlas composed with `A` is
defined at time `t` if and only if the trajectory for `w` is. -/
theorem mem_flowDomain_parallelVectorField_chartedSpaceComp_iff :
    letI := A.toHomeomorph.chartedSpaceComp M
    (t, x) ∈ flowDomain (parallelVectorField (A w) : (x : M) → TangentSpace 𝓘(ℝ, E') x) ↔
      (t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) := by
  let := A.toHomeomorph.chartedSpaceComp M
  have h (y : M) := A.hasMFDerivAt_id_chartedSpaceComp y
  have h' (y : M) := A.hasMFDerivAt_id_chartedSpaceComp_symm y
  rw [mem_flowDomain, mem_flowDomain]
  refine ⟨fun ht ↦ MDifferentiable.maximalIntegralCurveInterval_subset (f := id)
      (fun y ↦ (h' y).mdifferentiableAt) (fun y ↦ ?_) x ht,
    fun ht ↦ MDifferentiable.maximalIntegralCurveInterval_subset (f := id)
      (fun y ↦ (h y).mdifferentiableAt) (fun y ↦ ?_) x ht⟩
  -- What remains in both cases is an equation in `E` or `E'`, stated in the tangent space at `y`,
  -- which is this space by definition.
  · rw [(h' y).mfderiv, parallelVectorField_def, parallelVectorField_def]
    exact A.symm_apply_apply w
  · rw [(h y).mfderiv, parallelVectorField_def, parallelVectorField_def]
    rfl

variable (w t x) in
/-- The flow of the parallel vector field of `A w` for the atlas composed with `A` is the flow of
the parallel vector field of `w`. -/
theorem flowOf_parallelVectorField_chartedSpaceComp [HasGroupoid M (translationGroupoid E)]
    [T2Space M] :
    letI := A.toHomeomorph.chartedSpaceComp M
    flowOf (parallelVectorField (A w) : (x : M) → TangentSpace 𝓘(ℝ, E') x) t x =
      flowOf (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) t x := by
  let := A.toHomeomorph.chartedSpaceComp M
  have := A.hasGroupoid_translationGroupoid_chartedSpaceComp M
  have h (y : M) := A.hasMFDerivAt_id_chartedSpaceComp y
  refine (MDifferentiable.apply_flowOf_of_mem_imp (f := id) (fun y ↦ (h y).mdifferentiableAt)
    (fun y ↦ contMDiff_parallelVectorField M (A w) 1 y) (fun y ↦ ?_)
    A.mem_flowDomain_parallelVectorField_chartedSpaceComp_iff.1).symm
  rw [(h y).mfderiv, parallelVectorField_def, parallelVectorField_def]
  -- Both sides are `A w`, on the left in the tangent space at `y`, which is `E'` by definition.
  rfl

end Flow

end ContinuousLinearEquiv
