/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Maps
public import TauCeti.Topology.UniformSpace.Matrix
import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Level

/-!
# Completions of operator spaces

The completion of an operator space `E` is an operator space, for the continuous extensions of the
matrix norms of `E`. Matrices over `E` are dense in the matrices over the completion
(`DenseRange.matrix_map`), so this is the only operator space structure on the completion for which
the inclusion of `E` is a complete isometry, and a continuous linear map on the completion is a
complete contraction as soon as its restriction to `E` is one.

## Main declarations

* `TauCeti.OperatorSpace.instCompletion`: the operator space structure on
  `UniformSpace.Completion E`.
* `TauCeti.OperatorSpace.matrixNorm_map_coe_completion`,
  `TauCeti.OperatorSpace.isCompleteIsometry_toComplₗᵢ`: the inclusion of `E` in its completion is
  a complete isometry.
* `TauCeti.OperatorSpace.eq_instCompletion`: the only operator space structure on the completion
  for which the inclusion of `E` is a complete isometry.
* `TauCeti.OperatorSpace.isCompleteContraction_of_comp_toComplₗᵢ`,
  `TauCeti.OperatorSpace.isCompleteIsometry_of_comp_toComplₗᵢ`: a continuous linear map on the
  completion is a complete contraction, or a complete isometry, when its restriction to `E` is.

## References

* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000, Chapter 2.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003, Chapter 2.
-/

public section

open Matrix CStarMatrix UniformSpace
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable {m n p q E : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace E]

private theorem uniformContinuous_matrixNorm :
    UniformContinuous (matrixNorm : Matrix m n E → ℝ) :=
  letI := matrixNormedAddCommGroup m n E
  uniformContinuous_norm (E := Matrix m n E)

/-- The continuous extension of the matrix norm to matrices over the completion. -/
private noncomputable def complNorm : Matrix m n (Completion E) → ℝ :=
  (((Completion.isUniformInducing_coe E).matrix_map (m := m) (n := n)).isDenseInducing
    (Completion.denseRange_coe (X := E)).matrix_map).extend matrixNorm

private theorem complNorm_map_coe (x : Matrix m n E) :
    complNorm (x.map ((↑) : E → Completion E)) = matrixNorm x :=
  uniformly_extend_of_ind (Completion.isUniformInducing_coe E).matrix_map
    (Completion.denseRange_coe (X := E)).matrix_map uniformContinuous_matrixNorm x

private theorem continuous_complNorm :
    Continuous (complNorm : Matrix m n (Completion E) → ℝ) :=
  (uniformContinuous_uniformly_extend (Completion.isUniformInducing_coe E).matrix_map
    (Completion.denseRange_coe (X := E)).matrix_map uniformContinuous_matrixNorm).continuous

private theorem complNorm_nonneg (x : Matrix m n (Completion E)) : 0 ≤ complNorm x :=
  (Completion.denseRange_coe (X := E)).matrix_map.induction_on x
    (isClosed_le continuous_const continuous_complNorm) fun y ↦
      (complNorm_map_coe y).symm ▸ matrixNorm_nonneg y

private theorem complNorm_submatrix_equiv (x : Matrix m n (Completion E)) (e : p ≃ m)
    (f : q ≃ n) : complNorm (x.submatrix e f) = complNorm x :=
  (Completion.denseRange_coe (X := E)).matrix_map.induction_on x
    (isClosed_eq (continuous_complNorm.comp (continuous_id.matrix_submatrix e f))
      continuous_complNorm)
    fun y ↦ by
      rw [submatrix_map, complNorm_map_coe, complNorm_map_coe, matrixNorm_submatrix_equiv]

private theorem complNorm_fromBlocks (x : Matrix m n (Completion E))
    (y : Matrix p q (Completion E)) :
    complNorm (fromBlocks x 0 0 y) = max (complNorm x) (complNorm y) := by
  refine (Completion.denseRange_coe (X := E)).matrix_map.induction_on x (isClosed_eq
    (continuous_complNorm.comp (continuous_id.matrix_fromBlocks continuous_const continuous_const
      continuous_const)) (continuous_complNorm.max continuous_const)) fun x ↦ ?_
  refine (Completion.denseRange_coe (X := E)).matrix_map.induction_on y (isClosed_eq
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
  refine (Completion.denseRange_coe (X := E)).matrix_map.induction_on x
    (isClosed_le (continuous_complNorm.comp ?_)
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
  -- This is the body of the private `complNorm`: the data of a public instance may only mention
  -- public declarations. So `finMatrixNorm` is `complNorm` by definition, and the proof fields,
  -- whose proofs may use private lemmas, apply the lemmas about `complNorm` through `by exact`.
  finMatrixNorm m n :=
    IsDenseInducing.extend (i := fun x : Matrix (Fin m) (Fin n) E ↦ x.map (↑))
      (((Completion.isUniformInducing_coe E).matrix_map (m := Fin m) (n := Fin n)).isDenseInducing
        (Completion.denseRange_coe (X := E)).matrix_map) matrixNorm
  finMatrixNorm_nonneg x := by exact complNorm_nonneg x
  finMatrixNorm_one_one x := by
    refine (Completion.denseRange_coe (X := E)).matrix_map.induction_on x (isClosed_eq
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
@[simp, grind .]
theorem isCompleteIsometry_toComplₗᵢ :
    (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E).toLinearMap.IsCompleteIsometry :=
  LinearMap.isCompleteIsometry_def.2 fun _ _ x ↦ matrixNorm_map_coe_completion x

/-- The operator space structure of the completion is the only one for which the inclusion of `E`
is a complete isometry: matrix norms are continuous, and the matrices over `E` are dense. -/
theorem eq_instCompletion (s : OperatorSpace (Completion E))
    (h : letI := s; (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E).toLinearMap.IsCompleteIsometry) :
    s = instCompletion := by
  -- `s` is a local instance here, so the structure `instCompletion` is given explicitly.
  ext m n x
  rw [← matrixNorm_fin, ← @matrixNorm_fin _ _ _ instCompletion]
  refine (Completion.denseRange_coe (X := E)).matrix_map.induction_on x
    (isClosed_eq continuous_matrixNorm (@continuous_matrixNorm _ _ _ _ _ _ _ instCompletion))
    fun y ↦ ?_
  rw [matrixNorm_map_coe_completion]
  simpa using h.matrixNorm_map y

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace F]

/-- A continuous linear map on the completion of an operator space is a complete contraction as
soon as its restriction to `E` is one. For instance, the continuous extension of a complete
contraction from `E` to a complete operator space is a complete contraction. -/
theorem isCompleteContraction_of_comp_toComplₗᵢ {v : Completion E →ₗ[ℂ] F} (hv : Continuous v)
    (h : (v ∘ₗ (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E).toLinearMap).IsCompleteContraction) :
    v.IsCompleteContraction := by
  refine LinearMap.isCompleteContraction_def.2 fun m n x ↦ ?_
  refine (Completion.denseRange_coe (X := E)).matrix_map.induction_on x (isClosed_le
    (continuous_matrixNorm.comp (continuous_id.matrix_map hv)) continuous_matrixNorm) fun y ↦ ?_
  rw [matrixNorm_map_coe_completion, Matrix.map_map]
  simpa using h.matrixNorm_map_le y

/-- A continuous linear map on the completion of an operator space is a complete isometry as soon
as its restriction to `E` is one. -/
theorem isCompleteIsometry_of_comp_toComplₗᵢ {v : Completion E →ₗ[ℂ] F} (hv : Continuous v)
    (h : (v ∘ₗ (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E).toLinearMap).IsCompleteIsometry) :
    v.IsCompleteIsometry := by
  refine LinearMap.isCompleteIsometry_def.2 fun m n x ↦ ?_
  refine (Completion.denseRange_coe (X := E)).matrix_map.induction_on x (isClosed_eq
    (continuous_matrixNorm.comp (continuous_id.matrix_map hv)) continuous_matrixNorm) fun y ↦ ?_
  rw [matrixNorm_map_coe_completion, Matrix.map_map]
  simpa using h.matrixNorm_map y

end OperatorSpace

end TauCeti
