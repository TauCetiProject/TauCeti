/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint.MatrixOrthonormal.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Subgroup.Units

/-!
# Groups of invertible operators as matrix groups

Let `E` be a finite-dimensional real or complex inner product space. An orthonormal basis `b` of `E`
gives an isomorphism of topological groups `(E →L[𝕜] E)ˣ ≃ₜ* GL ι 𝕜`
(`ContinuousLinearMap.unitsToMatrixOrthonormal b`). This file transports subgroups along it.

## Main definitions

* `Subgroup.toMatrixOrthonormal G b`: the group of the matrices of the elements of `G` in the
  orthonormal basis `b`.

## Main results

* `Subgroup.mem_toMatrixOrthonormal_iff`: an invertible matrix lies in the matrix group exactly when
  the operator with this matrix lies in `G`.
* `Subgroup.isClosed_toMatrixOrthonormal_iff`: the matrix group is closed exactly when `G` is.
* `Subgroup.toMatrixOrthonormal_mem_linearLieAlgebra_iff`: the Lie algebra of the matrix group
  consists of the matrices of the elements of the Lie algebra of `G`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace Subgroup

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Subgroup (E →L[𝕜] E)ˣ} (b : OrthonormalBasis ι 𝕜 E)

variable (G) in
/-- The group of the matrices of the elements of `G` in the orthonormal basis `b`. -/
def toMatrixOrthonormal : Subgroup (Matrix.GeneralLinearGroup ι 𝕜) :=
  G.map (ContinuousLinearMap.unitsToMatrixOrthonormal b :
    (E →L[𝕜] E)ˣ →* Matrix.GeneralLinearGroup ι 𝕜)

variable (G) in
/-- The matrix group of `G` is the image of `G` under
`ContinuousLinearMap.unitsToMatrixOrthonormal b`. -/
theorem toMatrixOrthonormal_def : G.toMatrixOrthonormal b =
    G.map (ContinuousLinearMap.unitsToMatrixOrthonormal b :
      (E →L[𝕜] E)ˣ →* Matrix.GeneralLinearGroup ι 𝕜) := by
  rfl

/-- The matrix group of the group of all invertible operators is the general linear group. -/
@[simp]
theorem toMatrixOrthonormal_top :
    (⊤ : Subgroup (E →L[𝕜] E)ˣ).toMatrixOrthonormal b = ⊤ := by
  rw [toMatrixOrthonormal_def]
  exact map_top_of_surjective _ (ContinuousLinearMap.unitsToMatrixOrthonormal b).surjective

/-- The matrix of an invertible operator belongs to the matrix group of `G` exactly when the operator
belongs to `G`. -/
@[simp]
theorem unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff {g : (E →L[𝕜] E)ˣ} :
    ContinuousLinearMap.unitsToMatrixOrthonormal b g ∈ G.toMatrixOrthonormal b ↔ g ∈ G :=
  mem_map_iff_mem (f := (ContinuousLinearMap.unitsToMatrixOrthonormal b :
    (E →L[𝕜] E)ˣ →* Matrix.GeneralLinearGroup ι 𝕜))
    (ContinuousLinearMap.unitsToMatrixOrthonormal b).injective

/-- An invertible matrix belongs to the matrix group of `G` exactly when its inverse image under
`ContinuousLinearMap.unitsToMatrixOrthonormal b`, the operator with this matrix, belongs to `G`. -/
theorem mem_toMatrixOrthonormal_iff {g : Matrix.GeneralLinearGroup ι 𝕜} :
    g ∈ G.toMatrixOrthonormal b ↔ (ContinuousLinearMap.unitsToMatrixOrthonormal b).symm g ∈ G := by
  rw [← unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff b, ContinuousMulEquiv.apply_symm_apply]

/-- The group of matrices is closed exactly when `G` is. -/
theorem isClosed_toMatrixOrthonormal_iff :
    IsClosed (G.toMatrixOrthonormal b : Set (Matrix.GeneralLinearGroup ι 𝕜)) ↔
      IsClosed (G : Set (E →L[𝕜] E)ˣ) := by
  rw [toMatrixOrthonormal_def, coe_map]
  exact (ContinuousLinearMap.unitsToMatrixOrthonormal b).toHomeomorph.isClosed_image

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

/-- The matrix of `A` lies in the Lie algebra of the group of matrices exactly when `A` lies in the
Lie algebra of `G`. -/
@[simp]
theorem toMatrixOrthonormal_mem_linearLieAlgebra_iff [NormedAlgebra ℝ (E →L[𝕜] E)]
    {A : E →L[𝕜] E} :
    ContinuousLinearMap.toMatrixOrthonormal b A ∈ (G.toMatrixOrthonormal b).linearLieAlgebra ↔
      A ∈ G.linearLieAlgebra := by
  simp only [mem_linearLieAlgebra_iff,
    ← map_real_smul _ (ContinuousLinearMap.continuous_toMatrixOrthonormal b),
    ← ContinuousLinearMap.unitsToMatrixOrthonormal_expUnit,
    unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff]

end Subgroup
