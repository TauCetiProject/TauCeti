/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Concrete
import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Level

/-!
# Completions of operator spaces

The completion of an operator space `E` is an operator space, for the continuous extensions of the
matrix norms of `E`. Matrices over `E` are dense in the matrices over the completion, so this is
the only operator space structure on the completion for which the inclusion of `E` is a complete
isometry.

## Main declarations

* `TauCeti.OperatorSpace.instCompletion`: the operator space structure on
  `UniformSpace.Completion E`.
* `TauCeti.OperatorSpace.matrixNorm_map_coe_completion`,
  `TauCeti.OperatorSpace.isCompleteIsometry_toComplₗᵢ`: the inclusion of `E` in its completion is
  a complete isometry.
* `TauCeti.OperatorSpace.denseRange_map_coe_completion`: the matrices over `E` are dense in the
  matrices over the completion.
-/

public section

open Matrix CStarMatrix UniformSpace
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable {m n p q E : Type*} [NormedAddCommGroup E]

/-- The matrices over a normed space `E` are dense in the matrices over its completion, for the
entrywise topology. -/
theorem denseRange_map_coe_completion :
    DenseRange fun x : Matrix m n E ↦ x.map ((↑) : E → Completion E) :=
  DenseRange.piMap fun _ : m ↦ DenseRange.piMap fun _ : n ↦ Completion.denseRange_coe

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

omit [Fintype m] [Fintype n] in
open scoped Matrix.Norms.Elementwise in
private theorem isUniformInducing_map_coe [Finite m] [Finite n] :
    IsUniformInducing fun x : Matrix m n E ↦ x.map ((↑) : E → Completion E) :=
  letI := Fintype.ofFinite m
  letI := Fintype.ofFinite n
  (AddMonoidHomClass.isometry_of_norm
    ((Completion.toCompl : E →+ Completion E).mapMatrix : Matrix m n E →+ _)
    fun x ↦ Matrix.norm_map_eq x _ Completion.norm_coe).isUniformInducing

variable [NormedSpace ℂ E] [OperatorSpace E]

private theorem uniformContinuous_matrixNorm :
    UniformContinuous (matrixNorm : Matrix m n E → ℝ) :=
  letI := matrixNormedAddCommGroup m n E
  uniformContinuous_norm (E := Matrix m n E)

/-- The continuous extension of the matrix norm to matrices over the completion. -/
private noncomputable def complNorm : Matrix m n (Completion E) → ℝ :=
  (isUniformInducing_map_coe.isDenseInducing denseRange_map_coe_completion).extend matrixNorm

private theorem complNorm_map_coe (x : Matrix m n E) :
    complNorm (x.map ((↑) : E → Completion E)) = matrixNorm x :=
  uniformly_extend_of_ind isUniformInducing_map_coe denseRange_map_coe_completion
    uniformContinuous_matrixNorm x

private theorem continuous_complNorm :
    Continuous (complNorm : Matrix m n (Completion E) → ℝ) :=
  (uniformContinuous_uniformly_extend isUniformInducing_map_coe denseRange_map_coe_completion
    uniformContinuous_matrixNorm).continuous

private theorem complNorm_nonneg (x : Matrix m n (Completion E)) : 0 ≤ complNorm x :=
  denseRange_map_coe_completion.induction_on x (isClosed_le continuous_const continuous_complNorm)
    fun y ↦ (complNorm_map_coe y).symm ▸ matrixNorm_nonneg y

private theorem complNorm_submatrix_equiv (x : Matrix m n (Completion E)) (e : p ≃ m)
    (f : q ≃ n) : complNorm (x.submatrix e f) = complNorm x :=
  denseRange_map_coe_completion.induction_on x
    (isClosed_eq (continuous_complNorm.comp (continuous_id.matrix_submatrix e f))
      continuous_complNorm)
    fun y ↦ by
      rw [submatrix_map, complNorm_map_coe, complNorm_map_coe, matrixNorm_submatrix_equiv]

private theorem complNorm_fromBlocks (x : Matrix m n (Completion E))
    (y : Matrix p q (Completion E)) :
    complNorm (fromBlocks x 0 0 y) = max (complNorm x) (complNorm y) := by
  refine denseRange_map_coe_completion.induction_on x (isClosed_eq
    (continuous_complNorm.comp (continuous_id.matrix_fromBlocks continuous_const continuous_const
      continuous_const)) (continuous_complNorm.max continuous_const)) fun x ↦ ?_
  refine denseRange_map_coe_completion.induction_on y (isClosed_eq
    (continuous_complNorm.comp (continuous_const.matrix_fromBlocks continuous_const
      continuous_const continuous_id)) (continuous_const.max continuous_complNorm)) fun y ↦ ?_
  have h : fromBlocks (x.map ((↑) : E → Completion E)) 0 0 (y.map (↑)) =
      (fromBlocks x 0 0 y).map (↑) := by
    rw [fromBlocks_map, Matrix.map_zero _ Completion.coe_zero,
      Matrix.map_zero _ Completion.coe_zero]
  rw [h, complNorm_map_coe, complNorm_map_coe, complNorm_map_coe, matrixNorm_fromBlocks]

private theorem complNorm_scalarMulMul_le (α : Matrix p m ℂ) (x : Matrix m n (Completion E))
    (β : Matrix n q ℂ) :
    complNorm (scalarMulMul α x β) ≤ ‖ofMatrix α‖ * complNorm x * ‖ofMatrix β‖ := by
  refine denseRange_map_coe_completion.induction_on x (isClosed_le (continuous_complNorm.comp ?_)
    ((continuous_const.mul continuous_complNorm).mul continuous_const)) fun y ↦ ?_
  · refine continuous_matrix fun i j ↦ ?_
    simp only [scalarMulMul_apply]
    fun_prop
  · have h := map_scalarMulMul (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)).toLinearMap α y β
    rw [LinearIsometry.coe_toLinearMap, Completion.coe_toComplₗᵢ] at h
    rw [← h, complNorm_map_coe, complNorm_map_coe]
    exact matrixNorm_scalarMulMul_le α y β

/-- The completion of an operator space is an operator space, for the continuous extensions of
the matrix norms. -/
noncomputable instance instCompletion : OperatorSpace (Completion E) where
  finMatrixNorm m n :=
    IsDenseInducing.extend (i := fun x : Matrix (Fin m) (Fin n) E ↦ x.map (↑))
      (by exact isUniformInducing_map_coe.isDenseInducing denseRange_map_coe_completion) matrixNorm
  finMatrixNorm_nonneg x := by exact complNorm_nonneg x
  finMatrixNorm_one_one x := by
    refine denseRange_map_coe_completion.induction_on x (isClosed_eq
      (by exact continuous_complNorm) (continuous_id.matrix_elem 0 0).norm) fun y ↦ ?_
    refine (complNorm_map_coe y).trans ?_
    simp [matrixNorm_of_unique]
  finMatrixNorm_fromBlocks x y := by
    exact (complNorm_submatrix_equiv _ _ _).trans (complNorm_fromBlocks x y)
  finMatrixNorm_scalarMulMul_le α x β := by exact complNorm_scalarMulMul_le α x β

/-- The norm of a matrix over an operator space `E` is unchanged in the completion of `E`. -/
@[simp]
theorem matrixNorm_map_coe_completion (x : Matrix m n E) :
    matrixNorm (x.map ((↑) : E → Completion E)) = matrixNorm x :=
  (matrixNorm_def _).trans ((complNorm_submatrix_equiv _ _ _).trans (complNorm_map_coe x))

/-- The inclusion of an operator space in its completion is a complete isometry. -/
theorem isCompleteIsometry_toComplₗᵢ :
    IsCompleteIsometry (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E).toLinearMap :=
  isCompleteIsometry_def.2 fun _ _ x ↦ matrixNorm_map_coe_completion x

end OperatorSpace

end TauCeti
