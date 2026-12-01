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
`V →L[ℝ] V` to `Module.End ℝ V`, which lands in `so(V)` exactly
(`ContinuousLinearMap.coe_mem_skewAdjointLieSubalgebra_innerₗ_iff`).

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
/-- The coercion of the skew-adjoint elements of the star algebra `V →L[ℝ] V` to the skew-adjoint
endomorphisms `so(V)`, as a linear map. -/
private def skewAdjointToSoₗ :
    TauCeti.skewAdjoint.lieSubalgebra ℝ (V →L[ℝ] V) →ₗ[ℝ] skewAdjointLieSubalgebra (innerₗ V) where
  toFun A := ⟨((A : V →L[ℝ] V) : Module.End ℝ V),
    ContinuousLinearMap.coe_mem_skewAdjointLieSubalgebra_innerₗ_iff.2
      (TauCeti.skewAdjoint.mem_lieSubalgebra.1 A.property)⟩
  map_add' A B := Subtype.ext (by simp)
  map_smul' c A := Subtype.ext (by simp)

private theorem coe_skewAdjointToSoₗ_apply
    (A : TauCeti.skewAdjoint.lieSubalgebra ℝ (V →L[ℝ] V)) :
    (skewAdjointToSoₗ V A : Module.End ℝ V) = ((A : V →L[ℝ] V) : Module.End ℝ V) :=
  (rfl)

variable (V) in
/-- The coercion of the skew-adjoint elements of the star algebra `V →L[ℝ] V` to the skew-adjoint
endomorphisms `so(V)` preserves the commutator. -/
private def skewAdjointToSo :
    TauCeti.skewAdjoint.lieSubalgebra ℝ (V →L[ℝ] V) →ₗ⁅ℝ⁆ skewAdjointLieSubalgebra (innerₗ V) :=
  { skewAdjointToSoₗ V with
    map_lie' := fun {A B} ↦ Subtype.ext <| by
      simp only [LinearMap.toFun_eq_coe, coe_skewAdjointToSoₗ_apply, LieSubalgebra.coe_bracket,
        Ring.lie_def, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_mul] }

private theorem coe_skewAdjointToSo_apply (A : TauCeti.skewAdjoint.lieSubalgebra ℝ (V →L[ℝ] V)) :
    (skewAdjointToSo V A : Module.End ℝ V) = ((A : V →L[ℝ] V) : Module.End ℝ V) :=
  coe_skewAdjointToSoₗ_apply A

private theorem bijective_skewAdjointToSo : Function.Bijective (skewAdjointToSo V) := by
  refine ⟨fun A B h ↦ Subtype.ext (ContinuousLinearMap.coe_injective ?_), fun A ↦ ?_⟩
  · simpa [coe_skewAdjointToSo_apply] using congrArg Subtype.val h
  · -- In finite dimension every endomorphism is continuous.
    refine ⟨⟨LinearMap.toContinuousLinearMap (A : Module.End ℝ V),
      TauCeti.skewAdjoint.mem_lieSubalgebra.2 <|
        ContinuousLinearMap.coe_mem_skewAdjointLieSubalgebra_innerₗ_iff.1 ?_⟩, Subtype.ext ?_⟩
    · simp
    · simp [coe_skewAdjointToSo_apply]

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
    (LieEquiv.ofBijective (skewAdjointToSo V) bijective_skewAdjointToSo)

/-- The element of `so(V)` attached to `ξ` is the differential of the inclusion `O(V) → V →L[ℝ] V`
at the identity, applied to `ξ`. -/
@[simp]
theorem coe_orthogonalLieAlgebraEquiv_apply
    (ξ : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))) :
    (orthogonalLieAlgebraEquiv V ξ : Module.End ℝ V) =
      tangentSpaceCastModel 𝓘(ℝ, V →L[ℝ] V) (1 : V →L[ℝ] V)
        (mfderiv (Unitary.model (V →L[ℝ] V)) 𝓘(ℝ, V →L[ℝ] V) Subtype.val 1 ξ) := by
  rw [orthogonalLieAlgebraEquiv, LieEquiv.trans_apply, ← LieEquiv.coe_toLinearEquiv,
    LieEquiv.toLinearEquiv_ofBijective, LinearEquiv.ofBijective_apply, LieHom.coe_toLinearMap,
    coe_skewAdjointToSo_apply, Unitary.coe_lieAlgebraEquiv_apply]

end Orthogonal

end TauCeti
