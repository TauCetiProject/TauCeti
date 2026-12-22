/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Concrete
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# Examples of operator spaces

* For a compact space `X`, the operator space structure of the C⋆-algebra `C(X, ℂ)` is
  `M_n(C(X)) = C(X, M_n)`: the norm of a matrix of functions is the supremum over `X` of the
  operator norms of its values (`matrixNorm_continuousMap_le_iff`).
* The entrywise supremum norms on the matrices over `ℂ` are not the matrix norms of an operator
  space (`not_exists_operatorSpace_entrywise_sup`). Ruan's second axiom fails for the all-ones
  `2 × 2` matrix `x` and `α = [1, 1]`, `β = αᵀ`: here `‖α‖ = ‖β‖ = √2`, so the axiom would bound
  `α x β = 4` by `2`.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti.OperatorSpaceExample

section ContinuousMap

variable {X n : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype n]

/-- Evaluation of a matrix of continuous functions at the points of `X`, as an injective star
homomorphism `M_n(C(X)) → C(X, M_n)`. -/
private def evalHom :
    CStarMatrix n n C(X, ℂ) →⋆ₙₐ[ℂ] C(X, CStarMatrix n n ℂ) where
  toFun x := ⟨fun t ↦ x.map fun f ↦ f t, continuous_matrix fun i j ↦ (x i j).continuous⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := ContinuousMap.ext fun t ↦ CStarMatrix.ext fun i j ↦ by
    -- Unfold the evaluation of the continuous map built in `toFun` at `t`, and `CStarMatrix.map`.
    change (x * y) i j t = ((x.map fun f ↦ f t) * y.map fun f ↦ f t) i j
    simp [CStarMatrix.mul_apply]
  map_star' _ := rfl

omit [CompactSpace X] in
private theorem evalHom_apply (x : CStarMatrix n n C(X, ℂ)) (t : X) :
    evalHom x t = x.map fun f ↦ f t :=
  (rfl)

omit [CompactSpace X] in
private theorem evalHom_injective : Function.Injective (evalHom (X := X) (n := n)) :=
  fun x y h ↦ by
    ext i j t
    exact congr($h t i j)

/-- `M_n(C(X)) = C(X, M_n)`: a matrix of continuous functions on a compact space has norm at most
`c` exactly when all of its values, which are scalar matrices, have norm at most `c`. -/
theorem matrixNorm_continuousMap_le_iff (x : Matrix n n C(X, ℂ)) {c : ℝ} (hc : 0 ≤ c) :
    OperatorSpace.matrixNorm x ≤ c ↔ ∀ t, ‖ofMatrix (x.map fun f ↦ f t)‖ ≤ c := by
  rw [OperatorSpace.matrixNorm_eq_norm_ofMatrix,
    ← NonUnitalStarAlgHom.norm_map (evalHom (X := X) (n := n)) evalHom_injective,
    ContinuousMap.norm_le _ hc]
  simp only [evalHom_apply, ofMatrix_map]

end ContinuousMap

section Entrywise

/-- The all-ones row of length two has operator norm at most `√2`. -/
private theorem norm_ones_row_sq :
    ‖ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)‖ ^ 2 ≤ 2 := by
  set r := ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)
  have h : r.conjTranspose.conjTranspose * r.conjTranspose =
      (2 : ℂ) • (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    simp [r, CStarMatrix.mul_apply, Subsingleton.elim i j]
  rw [← norm_conjTranspose, sq, ← norm_conjTranspose_mul_self, h, norm_smul]
  simp

/-- The all-ones column of length two has operator norm at most `√2`. -/
private theorem norm_ones_col_sq :
    ‖ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ)‖ ^ 2 ≤ 2 := by
  convert norm_ones_row_sq using 2
  rw [← norm_conjTranspose]
  congr 1
  ext
  simp

/-- **The entrywise supremum norms on matrices are not an operator space structure on `ℂ`**: no
operator space structure on `ℂ` gives every square matrix the largest absolute value of its
entries as its norm. -/
theorem not_exists_operatorSpace_entrywise_sup :
    ¬∃ s : OperatorSpace ℂ, ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ),
      s.matrixNorm x = ‖fun i j ↦ x i j‖ := by
  rintro ⟨s, hs⟩
  have h := s.matrixNorm_scalarMulMul_le (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)
    (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 2) ℂ) (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ)
  rw [hs, hs] at h
  have h4 : ‖fun i j ↦ scalarMulMul (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)
      (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 2) ℂ)
      (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ) i j‖ = 4 := by
    have : (fun i j ↦ scalarMulMul (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)
        (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 2) ℂ)
        (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ) i j) = fun _ _ ↦ (4 : ℂ) := by
      ext
      norm_num [scalarMulMul_apply]
    rw [this]
    simp
  have h1 : ‖fun i j : Fin 2 ↦ (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ = 1 := by
    simp
  rw [h4, h1, mul_one] at h
  nlinarith [norm_ones_row_sq, norm_ones_col_sq, two_mul_le_add_sq
    ‖ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)‖
    ‖ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ)‖]

end Entrywise

end TauCeti.OperatorSpaceExample
