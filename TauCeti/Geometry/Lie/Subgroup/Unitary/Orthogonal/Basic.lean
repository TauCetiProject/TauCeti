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
  space given by an element of the Lie algebra of `O(ι)`, read through an orthonormal basis, as a
  linear map; it carries the bracket to the commutator
  (`OrthonormalBasis.orthogonalLieAlgebraEnd_lie`), is read in coordinates by
  `OrthonormalBasis.repr_orthogonalLieAlgebraEnd`, and is skew-adjoint
  (`OrthonormalBasis.inner_orthogonalLieAlgebraEnd_left`).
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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]

/-- The **infinitesimal rotation** of `V` given by an element `ξ` of the Lie algebra of the
orthogonal group `O(ι)` of `EuclideanSpace ℝ ι`: the skew-adjoint endomorphism of
`EuclideanSpace ℝ ι` attached to `ξ` by `Unitary.lieAlgebraEquiv`, read in `V` through the
coordinates of the orthonormal basis `b`. It is linear in `ξ` and carries the bracket to the
commutator (`OrthonormalBasis.orthogonalLieAlgebraEnd_lie`). -/
def orthogonalLieAlgebraEnd (b : OrthonormalBasis ι ℝ V) :
    GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
      (unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) →ₗ[ℝ] (V →L[ℝ] V) :=
  b.repr.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toLinearMap ∘ₗ
    (TauCeti.skewAdjoint.lieSubalgebra ℝ
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).toSubmodule.subtype ∘ₗ
    (Unitary.lieAlgebraEquiv
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).toLinearEquiv.toLinearMap

/-- The infinitesimal rotation of `V` given by `ξ` is that of `EuclideanSpace ℝ ι`, read in the
coordinates of `b`. -/
theorem orthogonalLieAlgebraEnd_apply (b : OrthonormalBasis ι ℝ V)
    (ξ : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
      (unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))) (v : V) :
    b.orthogonalLieAlgebraEnd ξ v =
      b.repr.symm ((Unitary.lieAlgebraEquiv _ ξ :
        EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (b.repr v)) :=
  (rfl)

/-- In the coordinates of `b`, the infinitesimal rotation of `V` given by `ξ` is the
skew-adjoint endomorphism of `EuclideanSpace ℝ ι` attached to `ξ`. -/
@[simp]
theorem repr_orthogonalLieAlgebraEnd (b : OrthonormalBasis ι ℝ V)
    (ξ : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
      (unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))) (v : V) :
    b.repr (b.orthogonalLieAlgebraEnd ξ v) =
      (Unitary.lieAlgebraEquiv _ ξ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (b.repr v) := by
  rw [orthogonalLieAlgebraEnd_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The infinitesimal rotation carries the bracket of the Lie algebra of `O(ι)` to the
commutator of endomorphisms of `V`. -/
theorem orthogonalLieAlgebraEnd_lie (b : OrthonormalBasis ι ℝ V)
    (ξ η : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
      (unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))) :
    b.orthogonalLieAlgebraEnd ⁅ξ, η⁆ =
      b.orthogonalLieAlgebraEnd ξ * b.orthogonalLieAlgebraEnd η -
        b.orthogonalLieAlgebraEnd η * b.orthogonalLieAlgebraEnd ξ := by
  have h := congrArg Subtype.val ((Unitary.lieAlgebraEquiv
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).map_lie ξ η)
  rw [LieSubalgebra.coe_bracket, Ring.lie_def] at h
  -- Unfolding the definition, `b.orthogonalLieAlgebraEnd ζ` is the conjugate by `b.repr` of the
  -- skew-adjoint element attached to `ζ`.
  have hconj (ζ : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
      (unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))) :
      b.orthogonalLieAlgebraEnd ζ = b.repr.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
        (Unitary.lieAlgebraEquiv (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ζ :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    rfl
  rw [hconj, hconj, hconj, h, map_sub, map_mul, map_mul]

/-- The infinitesimal rotation of `V` given by an element of `o(ι)` is skew-adjoint. -/
theorem inner_orthogonalLieAlgebraEnd_left (b : OrthonormalBasis ι ℝ V)
    (ξ : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
      (unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))) (p q : V) :
    ⟪b.orthogonalLieAlgebraEnd ξ p, q⟫_ℝ = -⟪p, b.orthogonalLieAlgebraEnd ξ q⟫_ℝ := by
  have h := TauCeti.skewAdjoint.mem_lieSubalgebra.mp (Unitary.lieAlgebraEquiv _ ξ).property
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint] at h
  rw [← b.repr.inner_map_map (b.orthogonalLieAlgebraEnd ξ p) q, ← b.repr.inner_map_map p,
    repr_orthogonalLieAlgebraEnd, repr_orthogonalLieAlgebraEnd,
    ← ContinuousLinearMap.adjoint_inner_right, h]
  exact inner_neg_right _ _

end OrthonormalBasis
