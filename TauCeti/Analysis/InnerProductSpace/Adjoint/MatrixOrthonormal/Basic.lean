/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Continuous endomorphisms as matrices in an orthonormal basis

An orthonormal basis `b` of a finite-dimensional inner product space `E` identifies the star algebra
`E →L[𝕜] E` with a matrix algebra. Mathlib has this for `E →ₗ[𝕜] E`
(`LinearMap.toMatrixOrthonormal`) and, for the standard basis of Euclidean space, for `E →L[𝕜] E`
(`Matrix.toEuclideanCLM`). On units it is an isomorphism `(E →L[𝕜] E)ˣ ≃ₜ* GL ι 𝕜` of topological
groups, which carries the isometries to the unitary matrices.

## Main definitions

* `ContinuousLinearMap.toMatrixOrthonormal b`: the star algebra isomorphism from `E →L[𝕜] E` to
  matrices.
* `ContinuousLinearMap.unitsToMatrixOrthonormal b`: the isomorphism of topological groups from
  `(E →L[𝕜] E)ˣ` to `GL ι 𝕜`.

## Main results

* `ContinuousLinearMap.toMatrixOrthonormal_symm_apply_apply`: the operator with matrix `M` sends
  `b j` to `∑ i, M i j • b i`.
* `ContinuousLinearMap.isHermitian_toMatrixOrthonormal_iff`: an operator is self-adjoint exactly
  when its matrix is Hermitian.
* `ContinuousLinearMap.toMatrixOrthonormal_mem_map_iff`: membership in the image of a subspace of
  operators.
* `ContinuousLinearMap.unitsToMatrixOrthonormal_expUnit`: compatibility with the exponential.
* `ContinuousLinearMap.toMatrixOrthonormal_mem_unitary_iff`,
  `ContinuousLinearMap.unitsToMatrixOrthonormal_mem_unitarySubgroup_iff`: an operator, or an
  invertible operator, is unitary exactly when its matrix is.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [FiniteDimensional 𝕜 E] [CompleteSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : OrthonormalBasis ι 𝕜 E)

/-- The isomorphism of star algebras from the continuous endomorphisms of a finite-dimensional inner
product space to matrices given by an orthonormal basis. -/
def toMatrixOrthonormal : (E →L[𝕜] E) ≃⋆ₐ[𝕜] Matrix ι ι 𝕜 :=
  StarAlgEquiv.trans
    (StarAlgEquiv.symm
      { LinearMap.toContinuousLinearMap with
        map_mul' := fun _ _ ↦ rfl
        map_star' := LinearMap.adjoint_toContinuousLinearMap })
    (LinearMap.toMatrixOrthonormal b)

/-- The matrix of a continuous endomorphism is the matrix of the underlying linear map. -/
theorem toMatrixOrthonormal_eq (A : E →L[𝕜] E) :
    toMatrixOrthonormal b A = LinearMap.toMatrixOrthonormal b (A : E →ₗ[𝕜] E) := by
  rfl

/-- The entries of the matrix of `A` are `⟪b i, A (b j)⟫`. -/
@[simp]
theorem toMatrixOrthonormal_apply_apply (A : E →L[𝕜] E) (i j : ι) :
    toMatrixOrthonormal b A i j = inner 𝕜 (b i) (A (b j)) := by
  rw [toMatrixOrthonormal_eq, LinearMap.toMatrixOrthonormal_apply_apply, coe_coe]

/-- The linear map underlying the operator with a given matrix. -/
theorem coe_toMatrixOrthonormal_symm (M : Matrix ι ι 𝕜) :
    ((toMatrixOrthonormal b).symm M : E →ₗ[𝕜] E) = (LinearMap.toMatrixOrthonormal b).symm M := by
  rw [StarAlgEquiv.eq_symm_apply, ← toMatrixOrthonormal_eq, StarAlgEquiv.apply_symm_apply]

/-- The operator with matrix `M` sends `b j` to `∑ i, M i j • b i`. -/
@[simp]
theorem toMatrixOrthonormal_symm_apply_apply (M : Matrix ι ι 𝕜) (j : ι) :
    (toMatrixOrthonormal b).symm M (b j) = ∑ i, M i j • b i := by
  rw [← b.sum_repr ((toMatrixOrthonormal b).symm M (b j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.repr_apply_apply, ← toMatrixOrthonormal_apply_apply, StarAlgEquiv.apply_symm_apply]

/-- An operator is unitary exactly when its matrix in an orthonormal basis is. -/
@[simp]
theorem toMatrixOrthonormal_mem_unitary_iff {A : E →L[𝕜] E} :
    toMatrixOrthonormal b A ∈ unitary (Matrix ι ι 𝕜) ↔ A ∈ unitary (E →L[𝕜] E) := by
  simp only [Unitary.mem_iff, ← map_star, ← map_mul, EmbeddingLike.map_eq_one_iff]

/-- An operator is self-adjoint exactly when its matrix in an orthonormal basis is Hermitian. -/
@[simp]
theorem isHermitian_toMatrixOrthonormal_iff {A : E →L[𝕜] E} :
    (toMatrixOrthonormal b A).IsHermitian ↔ IsSelfAdjoint A := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint, isSelfAdjoint_iff, isSelfAdjoint_iff, ← map_star,
    EmbeddingLike.apply_eq_iff_eq]

/-- An operator on a real space is self-adjoint exactly when its matrix in an orthonormal basis is
symmetric. -/
@[simp]
theorem isSymm_toMatrixOrthonormal_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] (b : OrthonormalBasis ι ℝ V) {A : V →L[ℝ] V} :
    (toMatrixOrthonormal b A).IsSymm ↔ IsSelfAdjoint A := by
  rw [← Matrix.isHermitian_iff_isSymm, isHermitian_toMatrixOrthonormal_iff]

/-- The matrix of `A` lies in the image of a subspace `S` exactly when `A` lies in `S`.

This is not a `simp` lemma: its left-hand side is not in `simp` normal form, by
`Submodule.mem_map_equiv`. -/
theorem toMatrixOrthonormal_mem_map_iff {S : Submodule 𝕜 (E →L[𝕜] E)} {A : E →L[𝕜] E} :
    toMatrixOrthonormal b A ∈ S.map (toMatrixOrthonormal b).toAlgEquiv.toLinearMap ↔ A ∈ S := by
  simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

theorem continuous_toMatrixOrthonormal : Continuous (toMatrixOrthonormal b) :=
  (toMatrixOrthonormal b).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

theorem continuous_toMatrixOrthonormal_symm : Continuous (toMatrixOrthonormal b).symm :=
  (toMatrixOrthonormal b).symm.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

/-- The isomorphism of topological groups from the invertible operators on a finite-dimensional
inner product space to a general linear group given by an orthonormal basis. -/
def unitsToMatrixOrthonormal : (E →L[𝕜] E)ˣ ≃ₜ* Matrix.GeneralLinearGroup ι 𝕜 :=
  Units.mapContinuousMulEquiv
    { (toMatrixOrthonormal b : (E →L[𝕜] E) ≃* Matrix ι ι 𝕜) with
      continuous_toFun := continuous_toMatrixOrthonormal b
      continuous_invFun := continuous_toMatrixOrthonormal_symm b }

@[simp]
theorem val_unitsToMatrixOrthonormal_apply (u : (E →L[𝕜] E)ˣ) :
    (unitsToMatrixOrthonormal b u : Matrix ι ι 𝕜) = toMatrixOrthonormal b u := by
  rfl

@[simp]
theorem val_unitsToMatrixOrthonormal_symm_apply (g : Matrix.GeneralLinearGroup ι 𝕜) :
    ((unitsToMatrixOrthonormal b).symm g : E →L[𝕜] E) = (toMatrixOrthonormal b).symm g := by
  rfl

/-- The isomorphism from invertible operators to invertible matrices preserves the star. -/
theorem unitsToMatrixOrthonormal_star (u : (E →L[𝕜] E)ˣ) :
    unitsToMatrixOrthonormal b (star u) = star (unitsToMatrixOrthonormal b u) :=
  Units.ext <| by simp only [val_unitsToMatrixOrthonormal_apply, Units.coe_star, map_star]

/-- The isomorphism from invertible operators to invertible matrices carries the exponential of an
operator to the exponential of its matrix. -/
theorem unitsToMatrixOrthonormal_expUnit [NormedAlgebra ℚ (E →L[𝕜] E)]
    [NormedAlgebra ℚ (Matrix ι ι 𝕜)] (A : E →L[𝕜] E) :
    unitsToMatrixOrthonormal b (TauCeti.expUnit A) =
      TauCeti.expUnit (toMatrixOrthonormal b A) := by
  refine Units.ext ?_
  rw [val_unitsToMatrixOrthonormal_apply, TauCeti.expUnit_coe, TauCeti.expUnit_coe]
  exact NormedSpace.map_exp (toMatrixOrthonormal b) (continuous_toMatrixOrthonormal b) A

/-- An invertible operator is unitary exactly when its matrix in an orthonormal basis is. -/
theorem unitsToMatrixOrthonormal_mem_unitarySubgroup_iff {u : (E →L[𝕜] E)ˣ} :
    unitsToMatrixOrthonormal b u ∈ unitarySubgroup (Matrix.GeneralLinearGroup ι 𝕜) ↔
      u ∈ unitarySubgroup (E →L[𝕜] E)ˣ := by
  simp only [mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff,
    val_unitsToMatrixOrthonormal_apply, toMatrixOrthonormal_mem_unitary_iff]

end ContinuousLinearMap
