/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
public import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# The Lie algebra of the orthogonal group

Let `V` be a finite-dimensional real inner product space. Its orthogonal group
`O(V) = unitary (V →L[ℝ] V)` is a Lie group (`TauCeti.Geometry.Manifold.Instances.Unitary`), and
its Lie algebra is isomorphic to `so(V) = skewAdjointLieSubalgebra (innerₗ V)`, the endomorphisms
`A` with `⟪A x, y⟫ = -⟪x, A y⟫`, with the commutator bracket: the differential at the identity of
the inclusion `O(V) → V →L[ℝ] V` is a Lie algebra isomorphism onto `so(V)`. This is the case
`R = V →L[ℝ] V` of the identification of the Lie algebra of a unitary group with the skew-adjoint
elements (`Unitary.lieAlgebraEquiv`), followed by the coercion of the skew-adjoint elements of
`V →L[ℝ] V` to `Module.End ℝ V`, a Lie algebra isomorphism onto `so(V)`
(`ContinuousLinearMap.skewAdjointLieSubalgebraInnerₗEquiv`).

## Main declarations

* `TauCeti.orthogonalLieAlgebraEquiv`: the Lie algebra of `O(V)` is isomorphic to `so(V)` as a Lie
  algebra.
-/

public section

noncomputable section

open Manifold

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

section Orthogonal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- **The Lie algebra of the orthogonal group is `so(V)`.** For a finite-dimensional real inner
product space `V`, the differential at the identity of the inclusion of the orthogonal group
`O(V) = unitary (V →L[ℝ] V)` into `V →L[ℝ] V` is an isomorphism of Lie algebras from its Lie algebra
onto the skew-adjoint endomorphisms `so(V) = skewAdjointLieSubalgebra (innerₗ V)`, with the
commutator bracket. -/
def orthogonalLieAlgebraEquiv :
    GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) ≃ₗ⁅ℝ⁆
      skewAdjointLieSubalgebra (innerₗ V) :=
  (Unitary.lieAlgebraEquiv (V →L[ℝ] V)).trans
    (ContinuousLinearMap.skewAdjointLieSubalgebraInnerₗEquiv V)

/-- The element of `so(V)` attached to `ξ` is the differential of the inclusion `O(V) → V →L[ℝ] V`
at the identity, applied to `ξ`. -/
@[simp]
theorem coe_orthogonalLieAlgebraEquiv_apply
    (ξ : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))) :
    (orthogonalLieAlgebraEquiv V ξ : Module.End ℝ V) =
      tangentSpaceCastModel 𝓘(ℝ, V →L[ℝ] V) (1 : V →L[ℝ] V)
        (mfderiv (Unitary.model (V →L[ℝ] V)) 𝓘(ℝ, V →L[ℝ] V) Subtype.val 1 ξ) := by
  simp [orthogonalLieAlgebraEquiv]

end Orthogonal

end TauCeti
