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
* `OrthonormalBasis.orthogonalLieAlgebraEnd`: the infinitesimal rotation of a real inner product
  space given by an element of the Lie algebra of `O(n)`, read through an orthonormal basis; it is
  skew-adjoint (`OrthonormalBasis.inner_orthogonalLieAlgebraEnd_left`).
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

namespace OrthonormalBasis

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The **infinitesimal rotation** of `V` given by an element `ξ` of the Lie algebra of the
orthogonal group `O(n)` of `ℝⁿ`: the skew-adjoint endomorphism of `ℝⁿ` attached to `ξ` by
`Unitary.lieAlgebraEquiv`, read in `V` through the coordinates of the orthonormal basis `b`. -/
def orthogonalLieAlgebraEnd (b : OrthonormalBasis (Fin n) ℝ V)
    (ξ : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) : V →L[ℝ] V :=
  (b.repr.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] V) ∘L
    (Unitary.lieAlgebraEquiv _ ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
      (b.repr.toContinuousLinearEquiv : V →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The infinitesimal rotation of `V` given by `ξ` is that of `ℝⁿ`, read in the coordinates of
`b`. -/
theorem orthogonalLieAlgebraEnd_apply (b : OrthonormalBasis (Fin n) ℝ V)
    (ξ : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) (v : V) :
    b.orthogonalLieAlgebraEnd ξ v =
      b.repr.symm ((Unitary.lieAlgebraEquiv _ ξ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (b.repr v)) :=
  (rfl)

/-- The infinitesimal rotation of `V` given by an element of `o(n)` is skew-adjoint. -/
theorem inner_orthogonalLieAlgebraEnd_left (b : OrthonormalBasis (Fin n) ℝ V)
    (ξ : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) (p q : V) :
    ⟪b.orthogonalLieAlgebraEnd ξ p, q⟫_ℝ = -⟪p, b.orthogonalLieAlgebraEnd ξ q⟫_ℝ := by
  have h := TauCeti.skewAdjoint.mem_lieSubalgebra.mp (Unitary.lieAlgebraEquiv _ ξ).property
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint] at h
  rw [← b.repr.inner_map_map (b.orthogonalLieAlgebraEnd ξ p) q, ← b.repr.inner_map_map p,
    orthogonalLieAlgebraEnd_apply, orthogonalLieAlgebraEnd_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    ← ContinuousLinearMap.adjoint_inner_right, h]
  exact inner_neg_right _ _

end OrthonormalBasis
