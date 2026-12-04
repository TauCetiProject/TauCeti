/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Generator
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

/-!
# The generator and the flow of a complete vector field

For complete `C¹` vector fields, the global flow construction recovers the given
field as its generator. A differentiable flow whose generator is `C¹` is the
global flow of that generator, by uniqueness of integral curves.

See J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 9.12.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A differentiable flow's generator is complete because its orbits exist for all time. -/
theorem isCompleteVectorField_generator {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) :
    IsCompleteVectorField (ϕ.generator I) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨fun t ↦ ϕ t x, ϕ.map_zero_apply x, Flow.isMIntegralCurve_orbit hϕ x⟩

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- The generator of the global flow of a complete `C¹` field is the field itself. -/
@[simp]
theorem generator_globalFlow {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField v) :
    (globalFlow v hv hc).generator I = v := by
  funext x
  have h := (isMIntegralCurve_globalFlow hv hc x 0).mfderiv
  rw [Flow.generator_def, h]
  -- In the scalar tangent model, the derivative map's `smulRight` application
  -- to the unit time vector reduces to multiplication by `1 : ℝ`.
  change (1 : ℝ) • v (globalFlow v hv hc 0 x) = v x
  rw [Flow.map_zero_apply, one_smul]

/-- A differentiable flow with a `C¹` generator is its generator's global flow. -/
@[simp]
theorem globalFlow_generator {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun))
    (hg : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, ϕ.generator I x⟩ : TangentBundle I M))) :
    globalFlow (ϕ.generator I) hg (isCompleteVectorField_generator hϕ) = ϕ := by
  ext t x
  simpa only [ϕ.map_zero_apply] using
    globalFlow_eq_of_isMIntegralCurve hg (isCompleteVectorField_generator hϕ)
      (Flow.isMIntegralCurve_orbit hϕ x) t

end TauCeti
