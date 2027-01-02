/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The dual of the tangent Lie algebra

For a Lie group `G` modelled on a finite-dimensional space `E` over a complete field `𝕜`, the
Lie algebra `𝔤 = GroupLieAlgebra I G` is the tangent space at the identity, which is `E` by
definition. Every linear functional on it is continuous, so the algebraic dual `Module.Dual 𝕜 𝔤`,
in which moment maps take their values, is identified with the continuous dual `StrongDual 𝕜 E`.

## Main definitions

* `TauCeti.Lie.dualEquivStrongDual`: the linear equivalence `Module.Dual 𝕜 𝔤 ≃ₗ[𝕜] StrongDual 𝕜 E`.

## Main results

* `TauCeti.Lie.dualEquivStrongDual_apply`,
  `TauCeti.Lie.toContinuousLinearMap_dualEquivStrongDual_symm`,
  `TauCeti.Lie.dualEquivStrongDual_symm_toContinuousLinearMap`: the equivalence is
  `LinearMap.toContinuousLinearMap`.
* `TauCeti.Lie.dualEquivStrongDual_symm_apply`: its inverse preserves values.
* `TauCeti.Lie.preimage_toContinuousLinearMap_singleton`: a level of a map into `Module.Dual 𝕜 𝔤`,
  read in the continuous dual, is a level of the map itself.
-/

public section

noncomputable section

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (𝕜 I G) in
/-- The identification of the algebraic dual of the Lie algebra `𝔤` of `G` with the continuous dual
`StrongDual 𝕜 E` of the model space, by `LinearMap.toContinuousLinearMap`. -/
def dualEquivStrongDual : Module.Dual 𝕜 (GroupLieAlgebra I G) ≃ₗ[𝕜] StrongDual 𝕜 E :=
  -- `GroupLieAlgebra I G` is `E` by definition, so a functional on `𝔤` is one on `E`.
  (LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] StrongDual 𝕜 E)

/-- The identification of `Module.Dual 𝕜 𝔤` with `StrongDual 𝕜 E` reads a functional on `𝔤` as a
continuous functional on `E`. -/
@[simp]
theorem dualEquivStrongDual_apply (ν : Module.Dual 𝕜 (GroupLieAlgebra I G)) :
    dualEquivStrongDual 𝕜 I G ν = (LinearMap.toContinuousLinearMap ν : StrongDual 𝕜 E) :=
  -- This unfolds the definition, and reads `GroupLieAlgebra I G` as `E`.
  (rfl)

/-- The functional on `𝔤` corresponding to a continuous functional `c` on `E` has the values of
`c`. -/
@[simp]
theorem dualEquivStrongDual_symm_apply (c : StrongDual 𝕜 E) (Z : GroupLieAlgebra I G) :
    (dualEquivStrongDual 𝕜 I G).symm c Z = c Z :=
  -- This unfolds the definition, and reads `GroupLieAlgebra I G` as `E`.
  (rfl)

/-- A continuous functional on `E`, read as a functional on `𝔤` and back, is unchanged. -/
@[simp]
theorem toContinuousLinearMap_dualEquivStrongDual_symm (c : StrongDual 𝕜 E) :
    (LinearMap.toContinuousLinearMap ((dualEquivStrongDual 𝕜 I G).symm c) : StrongDual 𝕜 E) =
      c := by
  rw [← dualEquivStrongDual_apply, LinearEquiv.apply_symm_apply]

/-- A functional on `𝔤`, read as a continuous functional on `E` and back, is unchanged. -/
@[simp]
theorem dualEquivStrongDual_symm_toContinuousLinearMap (ν : Module.Dual 𝕜 (GroupLieAlgebra I G)) :
    (dualEquivStrongDual 𝕜 I G).symm (LinearMap.toContinuousLinearMap ν : StrongDual 𝕜 E) = ν := by
  rw [← dualEquivStrongDual_apply, LinearEquiv.symm_apply_apply]

/-- The level at `c` of a map into `Module.Dual 𝕜 𝔤`, read in the continuous dual, is its level at
the functional corresponding to `c`. -/
theorem preimage_toContinuousLinearMap_singleton {X : Type*}
    (μ : X → Module.Dual 𝕜 (GroupLieAlgebra I G)) (c : StrongDual 𝕜 E) :
    (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual 𝕜 E)) ⁻¹' {c} =
      μ ⁻¹' {(dualEquivStrongDual 𝕜 I G).symm c} := by
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
    LinearEquiv.eq_symm_apply, dualEquivStrongDual_apply]

end TauCeti.Lie
