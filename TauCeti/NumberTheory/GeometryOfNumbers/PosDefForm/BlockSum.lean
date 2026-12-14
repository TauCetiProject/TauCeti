/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Orthogonal sums of positive definite forms

The *orthogonal sum* `A ⊕ B` of forms `A` of rank `n` and `B` of rank `m` is the block diagonal
form of rank `n + m` with diagonal blocks `A` and `B`, the coordinates of `A` coming first. On a
concatenated vector it evaluates as `(A ⊕ B)[(x, y)] = A[x] + B[y]`, its determinant is
`det A · det B`, and, when both ranks are positive, its minimum is `min (min A) (min B)`: a
nonzero integer vector `(x, y)` has `x ≠ 0` or `y ≠ 0`, and the minimum of each block is
attained at a vector `(x, 0)` or `(0, y)`.

## Main definitions

* `TauCeti.PosDefForm.blockSum A B`: the orthogonal sum `A ⊕ B`, the block diagonal matrix
  `fromBlocks A 0 0 B` reindexed along `Fin n ⊕ Fin m ≃ Fin (n + m)`.

## Main statements

* `TauCeti.PosDefForm.pairing_blockSum`, `TauCeti.PosDefForm.eval_blockSum`: the pairing and
  the value of `A ⊕ B` at concatenated vectors are the sums of those of `A` and `B`.
* `TauCeti.PosDefForm.det_blockSum`: `det (A ⊕ B) = det A · det B`.
* `TauCeti.PosDefForm.minimum_blockSum`: in positive ranks, `min (A ⊕ B) = min (min A) (min B)`.
-/

public section

open Matrix

namespace TauCeti

namespace PosDefForm

variable {n m : ℕ}

/-- The orthogonal sum `A ⊕ B` of a form `A` of rank `n` and a form `B` of rank `m`: the block
diagonal form of rank `n + m` with blocks `A` and `B`, the coordinates of `A` coming first. -/
def blockSum (A : PosDefForm n) (B : PosDefForm m) : PosDefForm (n + m) :=
  ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks A.val 0 0 B.val),
    (posDef_fromBlocks_zero₁₂_zero₂₁_iff.2 ⟨A.prop, B.prop⟩).submatrix
      finSumFinEquiv.symm.injective⟩

@[simp]
theorem coe_blockSum (A : PosDefForm n) (B : PosDefForm m) :
    ((blockSum A B : PosDefForm (n + m)) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks A.val 0 0 B.val) :=
  (rfl)

/-- The matrix of `A ⊕ B` acts on a concatenated vector blockwise. -/
theorem blockSum_mulVec_append (A : PosDefForm n) (B : PosDefForm m) (x : Fin n → ℝ)
    (y : Fin m → ℝ) :
    (blockSum A B).val *ᵥ Fin.append x y = Fin.append (A.val *ᵥ x) (B.val *ᵥ y) := by
  ext i
  induction i using Fin.addCases <;> simp [mulVec, dotProduct, Fin.sum_univ_add]

/-- `(A ⊕ B)[(x, y), (x', y')] = A[x, x'] + B[y, y']`. -/
@[simp]
theorem pairing_blockSum (A : PosDefForm n) (B : PosDefForm m) (x x' : Fin n → ℝ)
    (y y' : Fin m → ℝ) :
    (blockSum A B).pairing (Fin.append x y) (Fin.append x' y') =
      A.pairing x x' + B.pairing y y' := by
  rw [pairing_apply, pairing_apply, pairing_apply, blockSum_mulVec_append]
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- `(A ⊕ B)[(x, y)] = A[x] + B[y]`. -/
@[simp]
theorem eval_blockSum (A : PosDefForm n) (B : PosDefForm m) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (blockSum A B).eval (Fin.append x y) = A.eval x + B.eval y := by
  rw [← pairing_self, pairing_blockSum, pairing_self, pairing_self]

/-- The determinant of an orthogonal sum is the product of the determinants of its blocks. -/
theorem det_blockSum (A : PosDefForm n) (B : PosDefForm m) :
    (blockSum A B).val.det = A.val.det * B.val.det := by
  rw [coe_blockSum, det_reindex_self, det_fromBlocks_zero₂₁]

/-- The value of `A ⊕ B` at the concatenation of two integer vectors. -/
theorem eval_blockSum_intCast_append (A : PosDefForm n) (B : PosDefForm m) (u : Fin n → ℤ)
    (v : Fin m → ℤ) :
    (blockSum A B).eval (intCast (Fin.append u v)) = A.eval (intCast u) + B.eval (intCast v) := by
  have h : intCast (Fin.append u v) = Fin.append (intCast u) (intCast v) := by
    ext i
    induction i using Fin.addCases <;> simp [intCast_apply]
  rw [h, eval_blockSum]

/-- In positive ranks, the minimum of an orthogonal sum is the smaller of the minima of its
blocks. -/
theorem minimum_blockSum [NeZero n] [NeZero m] (A : PosDefForm n) (B : PosDefForm m) :
    (blockSum A B).minimum = min A.minimum B.minimum := by
  obtain ⟨x, hx, hxA⟩ := A.exists_eval_eq_minimum
  obtain ⟨y, hy, hyB⟩ := B.exists_eval_eq_minimum
  have hx0 : Fin.append x (0 : Fin m → ℤ) ≠ 0 := fun h ↦
    hx <| funext fun i ↦ by simpa using congrFun h (Fin.castAdd m i)
  have hy0 : Fin.append (0 : Fin n → ℤ) y ≠ 0 := fun h ↦
    hy <| funext fun i ↦ by simpa using congrFun h (Fin.natAdd n i)
  refine le_antisymm (le_min ?_ ?_) ((le_minimum_iff _).2 fun z hz ↦ ?_)
  · simpa [eval_blockSum_intCast_append, hxA, intCast_zero] using
      (blockSum A B).minimum_le_eval hx0
  · simpa [eval_blockSum_intCast_append, hyB, intCast_zero] using
      (blockSum A B).minimum_le_eval hy0
  rw [← Fin.append_castAdd_natAdd (f := z), eval_blockSum_intCast_append]
  by_cases hu : (fun i ↦ z (Fin.castAdd m i)) = 0
  · have hv : (fun i ↦ z (Fin.natAdd n i)) ≠ 0 := fun hv ↦ hz <| by
      rw [← Fin.append_castAdd_natAdd (f := z)]
      ext i
      induction i using Fin.addCases <;> simp [congrFun hu, congrFun hv]
    exact (min_le_right _ _).trans <| (B.minimum_le_eval hv).trans
      (le_add_of_nonneg_left (A.eval_nonneg _))
  · exact (min_le_left _ _).trans <| (A.minimum_le_eval hu).trans
      (le_add_of_nonneg_right (B.eval_nonneg _))

end PosDefForm

end TauCeti
