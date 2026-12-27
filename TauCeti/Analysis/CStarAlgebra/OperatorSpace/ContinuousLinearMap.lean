/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Concrete
public import TauCeti.Analysis.InnerProductSpace.Amplification
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.Adjoint.Norm

/-!
# The operator space of bounded operators between two inner product spaces

For complex inner product spaces `H` and `K`, the space `B(H, K)` of bounded operators is an
operator space: a matrix `x ∈ M_{m,n}(B(H, K))` acts as an operator from the Hilbert sum `Hⁿ` to
the Hilbert sum `Kᵐ`, and its norm is the norm of that operator. Neither space has to be complete.
When `H = K` is a Hilbert space, this is the operator space structure of the C⋆-algebra `B(H)`.

The structure `TauCeti.OperatorSpace.continuousLinearMap H K` is not a global instance, since for
`H = K` it would compete with `TauCeti.OperatorSpace.instCStarAlgebra`, to which it is equal but
not by definition.

## Main declarations

* `TauCeti.OperatorSpace.continuousLinearMap`: the operator space `B(H, K)`, with
  `TauCeti.OperatorSpace.matrixNorm_continuousLinearMap` (the norm of a matrix is the norm of the
  operator `Hⁿ → Kᵐ`) and `TauCeti.OperatorSpace.matrixNorm_continuousLinearMap_le_iff` (the norm
  tested on families of vectors).
* `TauCeti.OperatorSpace.matrixNorm_continuousLinearMap_eq_of_inner_eq`: transposing a matrix and
  replacing its entries by their adjoints preserves the norm.
* `TauCeti.OperatorSpace.continuousLinearMap_self`: for a Hilbert space `H`, this is the operator
  space structure of the C⋆-algebra `B(H)`.

## References

* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003.
-/

public section

open Matrix CStarMatrix ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem sum_norm_sq_le_opNorm (x : Matrix m n (H →L[ℂ] K)) (ξ : n → H) :
    ∑ i, ‖∑ j, x i j (ξ j)‖ ^ 2 ≤ ‖ofPiLpEntries (of.symm x)‖ ^ 2 * ∑ j, ‖ξ j‖ ^ 2 :=
  (norm_ofPiLpEntries_le_iff (opNorm_nonneg (ofPiLpEntries (of.symm x)))).1 le_rfl ξ

private theorem opNorm_submatrix_equiv (x : Matrix m n (H →L[ℂ] K)) (e : p ≃ m) (f : q ≃ n) :
    ‖ofPiLpEntries (of.symm (x.submatrix e f))‖ = ‖ofPiLpEntries (of.symm x)‖ := by
  have key {c : ℝ} (hc : 0 ≤ c) : ‖ofPiLpEntries (of.symm (x.submatrix e f))‖ ≤ c ↔
      ‖ofPiLpEntries (of.symm x)‖ ≤ c := by
    rw [norm_ofPiLpEntries_le_iff hc, norm_ofPiLpEntries_le_iff hc,
      (f.arrowCongr (.refl H)).forall_congr_left]
    refine forall_congr' fun ξ ↦ ?_
    rw [← e.sum_comp, ← f.sum_comp]
    simp [← f.sum_comp]
  exact le_antisymm ((key (opNorm_nonneg _)).2 le_rfl) ((key (opNorm_nonneg _)).1 le_rfl)

private theorem opNorm_fromBlocks (x : Matrix m n (H →L[ℂ] K)) (y : Matrix p q (H →L[ℂ] K)) :
    ‖ofPiLpEntries (of.symm (fromBlocks x 0 0 y))‖ =
      max ‖ofPiLpEntries (of.symm x)‖ ‖ofPiLpEntries (of.symm y)‖ := by
  refine le_antisymm ((norm_ofPiLpEntries_le_iff (by positivity)).2 fun ξ ↦ ?_) (max_le ?_ ?_)
  · simp only [of_symm_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, _root_.zero_apply,
      Finset.sum_const_zero, add_zero, zero_add, mul_add]
    refine add_le_add ((sum_norm_sq_le_opNorm x _).trans ?_)
      ((sum_norm_sq_le_opNorm y _).trans ?_) <;> gcongr
    exacts [le_max_left _ _, le_max_right _ _]
  · refine (norm_ofPiLpEntries_le_iff (opNorm_nonneg _)).2 fun ξ ↦ ?_
    simpa [Fintype.sum_sum_type] using sum_norm_sq_le_opNorm (fromBlocks x 0 0 y) (Sum.elim ξ 0)
  · refine (norm_ofPiLpEntries_le_iff (opNorm_nonneg _)).2 fun ξ ↦ ?_
    simpa [Fintype.sum_sum_type] using sum_norm_sq_le_opNorm (fromBlocks x 0 0 y) (Sum.elim 0 ξ)

private theorem opNorm_scalarMulMul_le (α : Matrix p m ℂ) (x : Matrix m n (H →L[ℂ] K))
    (β : Matrix n q ℂ) :
    ‖ofPiLpEntries (of.symm (scalarMulMul α x β))‖ ≤
      ‖ofMatrix α‖ * ‖ofPiLpEntries (of.symm x)‖ * ‖ofMatrix β‖ := by
  refine (norm_ofPiLpEntries_le_iff (by positivity)).2 fun ξ ↦ ?_
  have h (i : p) : ∑ j, scalarMulMul α x β i j (ξ j) =
      ∑ k, α i k • ∑ l, x k l (∑ j, β l j • ξ j) := by
    simp only [scalarMulMul_apply, _root_.sum_apply, _root_.smul_apply, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp only [of_symm_apply, h]
  calc _ ≤ ‖ofMatrix α‖ ^ 2 * ∑ k, ‖∑ l, x k l (∑ j, β l j • ξ j)‖ ^ 2 :=
        sum_norm_sum_smul_sq_le α fun k ↦ ∑ l, x k l (∑ j, β l j • ξ j)
    _ ≤ ‖ofMatrix α‖ ^ 2 * (‖ofPiLpEntries (of.symm x)‖ ^ 2 * ∑ l, ‖∑ j, β l j • ξ j‖ ^ 2) := by
        gcongr
        exact sum_norm_sq_le_opNorm x _
    _ ≤ ‖ofMatrix α‖ ^ 2 *
          (‖ofPiLpEntries (of.symm x)‖ ^ 2 * (‖ofMatrix β‖ ^ 2 * ∑ j, ‖ξ j‖ ^ 2)) := by
        gcongr
        exact sum_norm_sum_smul_sq_le β ξ
    _ = _ := by ring

variable (H K) in
/-- The operator space `B(H, K)` of bounded operators between complex inner product spaces: the
norm of a matrix in `M_{m,n}(B(H, K))` is its norm as an operator `Hⁿ → Kᵐ` between Hilbert
sums. -/
@[instance_reducible]
noncomputable def continuousLinearMap : OperatorSpace (H →L[ℂ] K) where
  finMatrixNorm _ _ x := ‖ofPiLpEntries (of.symm x)‖
  finMatrixNorm_nonneg _ := opNorm_nonneg _
  finMatrixNorm_one_one x := by
    have key {c : ℝ} (hc : 0 ≤ c) : ‖ofPiLpEntries (of.symm x)‖ ≤ c ↔ ‖x 0 0‖ ≤ c := by
      rw [norm_ofPiLpEntries_le_iff hc, opNorm_le_iff hc,
        (Equiv.funUnique (Fin 1) H).forall_congr]
      intro ξ
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
      simp
    exact le_antisymm ((key (opNorm_nonneg _)).2 le_rfl) ((key (opNorm_nonneg _)).1 le_rfl)
  finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ x y := by
    exact (opNorm_submatrix_equiv _ _ _).trans (opNorm_fromBlocks x y)
  finMatrixNorm_scalarMulMul_le α x β := by exact opNorm_scalarMulMul_le α x β

/-- The value of the field `finMatrixNorm` of `continuousLinearMap H K`. -/
private theorem finMatrixNorm_continuousLinearMap {k l : ℕ}
    (x : Matrix (Fin k) (Fin l) (H →L[ℂ] K)) :
    (continuousLinearMap H K).finMatrixNorm k l x = ‖ofPiLpEntries (of.symm x)‖ :=
  rfl

/-- The norm of a matrix over `B(H, K)` is its norm as an operator between Hilbert sums. -/
theorem matrixNorm_continuousLinearMap (x : Matrix m n (H →L[ℂ] K)) :
    (continuousLinearMap H K).matrixNorm x = ‖ofPiLpEntries (of.symm x)‖ := by
  rw [(continuousLinearMap H K).matrixNorm_def, finMatrixNorm_continuousLinearMap,
    opNorm_submatrix_equiv]

/-- A matrix `x` over `B(H, K)` has norm at most `c` exactly when
`∑ i, ‖∑ j, x i j (ξ j)‖² ≤ c² ∑ j, ‖ξ j‖²` for all families `ξ` of vectors of `H`. -/
theorem matrixNorm_continuousLinearMap_le_iff {x : Matrix m n (H →L[ℂ] K)} {c : ℝ} (hc : 0 ≤ c) :
    (continuousLinearMap H K).matrixNorm x ≤ c ↔
      ∀ ξ : n → H, ∑ i, ‖∑ j, x i j (ξ j)‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖ξ j‖ ^ 2 := by
  simp only [matrixNorm_continuousLinearMap, norm_ofPiLpEntries_le_iff hc, of_symm_apply]

/-- A matrix `x` over `B(H, K)` acts on families of vectors of `H` with norm at most `‖x‖`. -/
theorem sum_norm_sum_apply_sq_le (x : Matrix m n (H →L[ℂ] K)) (ξ : n → H) :
    ∑ i, ‖∑ j, x i j (ξ j)‖ ^ 2 ≤
      (continuousLinearMap H K).matrixNorm x ^ 2 * ∑ j, ‖ξ j‖ ^ 2 :=
  (matrixNorm_continuousLinearMap_le_iff (matrixNorm_continuousLinearMap x ▸ opNorm_nonneg _)).1
    le_rfl ξ

/-- Transposing a matrix over `B(H, K)` and replacing its entries by their adjoints gives a matrix
over `B(K, H)` of the same norm. The adjoints are given by their defining property, so that `H`
and `K` need not be complete. -/
theorem matrixNorm_continuousLinearMap_eq_of_inner_eq {x : Matrix m n (H →L[ℂ] K)}
    {y : Matrix n m (K →L[ℂ] H)} (h : ∀ i j ξ η, ⟪y j i η, ξ⟫_ℂ = ⟪η, x i j ξ⟫_ℂ) :
    (continuousLinearMap K H).matrixNorm y = (continuousLinearMap H K).matrixNorm x := by
  rw [matrixNorm_continuousLinearMap, matrixNorm_continuousLinearMap]
  refine norm_eq_of_inner_eq fun ξ η ↦ ?_
  simp only [PiLp.inner_apply, ofPiLpEntries_apply, of_symm_apply, sum_inner, inner_sum, h]
  exact Finset.sum_comm

/-- For Hilbert spaces, the conjugate transpose of a matrix over `B(H, K)` has the same norm. -/
theorem matrixNorm_continuousLinearMap_adjoint [CompleteSpace H] [CompleteSpace K]
    (x : Matrix m n (H →L[ℂ] K)) :
    (continuousLinearMap K H).matrixNorm (of fun j i ↦ adjoint (x i j)) =
      (continuousLinearMap H K).matrixNorm x :=
  matrixNorm_continuousLinearMap_eq_of_inner_eq fun _ _ _ _ ↦ by
    rw [of_apply, adjoint_inner_left]

/-- For a Hilbert space `H`, the operator space `B(H, H)` is the operator space of the
C⋆-algebra `B(H)`. -/
theorem continuousLinearMap_self [CompleteSpace H] :
    continuousLinearMap H H = instCStarAlgebra := by
  refine ext_of_square fun n x ↦ ?_
  have key {c : ℝ} (hc : 0 ≤ c) :
      (continuousLinearMap H H).matrixNorm x ≤ c ↔ matrixNorm x ≤ c := by
    rw [matrixNorm_continuousLinearMap_le_iff hc, matrixNorm_eq_norm_ofMatrix,
      norm_le_iff_forall_sum_norm_sq_le hc]
    simp only [ofMatrix_apply]
  exact le_antisymm ((key (matrixNorm_nonneg x)).2 le_rfl)
    ((key (matrixNorm_continuousLinearMap x ▸ opNorm_nonneg _)).1 le_rfl)

end OperatorSpace

end TauCeti
