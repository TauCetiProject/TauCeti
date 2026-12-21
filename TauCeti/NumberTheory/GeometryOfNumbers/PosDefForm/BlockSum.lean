/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Dual
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Orthogonal sums of positive definite forms

The *orthogonal sum* `A ⊕ B` of forms `A` of rank `n` and `B` of rank `m` is the block diagonal
form of rank `n + m` with diagonal blocks `A` and `B`, the coordinates of `A` coming first. On a
concatenated vector it evaluates as `(A ⊕ B)[(x, y)] = A[x] + B[y]`, its determinant is
`det A · det B`, and, when both ranks are positive, its minimum is `min (min A) (min B)`: a
nonzero integer vector `(x, y)` has `x ≠ 0` or `y ≠ 0`, and the minimum of each block is
attained at a vector `(x, 0)` or `(0, y)`. The minimal vectors of `A ⊕ B` are the vectors
`(x, 0)` with `x` minimal for `A` and the vectors `(0, y)` with `y` minimal for `B` when
`min A = min B`, and, when both ranks are positive and the minima differ, only those of the block
with the smaller minimum.

## Main definitions

* `TauCeti.PosDefForm.blockSum A B`: the orthogonal sum `A ⊕ B`, the block diagonal matrix
  `fromBlocks A 0 0 B` reindexed along `Fin n ⊕ Fin m ≃ Fin (n + m)`.

## Main statements

* `TauCeti.PosDefForm.pairing_blockSum`, `TauCeti.PosDefForm.eval_blockSum`: the pairing and
  the value of `A ⊕ B` at concatenated vectors are the sums of those of `A` and `B`.
* `TauCeti.PosDefForm.det_blockSum`: `det (A ⊕ B) = det A · det B`.
* `TauCeti.PosDefForm.dual_blockSum`: `(A ⊕ B)⁻¹ = A⁻¹ ⊕ B⁻¹`.
* `TauCeti.PosDefForm.minimum_blockSum`: in positive ranks, `min (A ⊕ B) = min (min A) (min B)`.
* `TauCeti.PosDefForm.append_mem_minimalVectors_blockSum_iff`: the minimal vectors of `A ⊕ B`
  in positive ranks.
* `TauCeti.PosDefForm.minimalVectors_blockSum_of_minimum_eq`,
  `TauCeti.PosDefForm.minimalVectors_blockSum_of_minimum_lt`,
  `TauCeti.PosDefForm.minimalVectors_blockSum_of_minimum_gt`: the minimal vectors of `A ⊕ B`
  as images of those of `A` and `B`.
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
  rw [coe_blockSum, reindex_fromBlocks_zero_zero_mulVec_append]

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

/-- The dual of an orthogonal sum is the orthogonal sum of the duals: `(A ⊕ B)⁻¹ = A⁻¹ ⊕ B⁻¹`. -/
@[simp]
theorem dual_blockSum (A : PosDefForm n) (B : PosDefForm m) :
    dual (blockSum A B) = blockSum (dual A) (dual B) := by
  refine Subtype.ext ?_
  rw [coe_dual, coe_blockSum, coe_blockSum, inv_reindex,
    inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true A.prop.isUnit B.prop.isUnit)]
  simp

/-- The value of `A ⊕ B` at the concatenation of two integer vectors. -/
theorem eval_blockSum_intCast_append (A : PosDefForm n) (B : PosDefForm m) (u : Fin n → ℤ)
    (v : Fin m → ℤ) :
    (blockSum A B).eval (intCast (Fin.append u v)) = A.eval (intCast u) + B.eval (intCast v) := by
  rw [intCast_append, eval_blockSum]

/-- In positive ranks, the minimum of an orthogonal sum is the smaller of the minima of its
blocks. -/
@[simp]
theorem minimum_blockSum [NeZero n] [NeZero m] (A : PosDefForm n) (B : PosDefForm m) :
    (blockSum A B).minimum = min A.minimum B.minimum := by
  obtain ⟨x, hx, hxA⟩ := A.exists_eval_eq_minimum
  obtain ⟨y, hy, hyB⟩ := B.exists_eval_eq_minimum
  refine le_antisymm (le_min ?_ ?_) ((le_minimum_iff _).2 fun z hz ↦ ?_)
  · simpa [eval_blockSum_intCast_append, hxA, intCast_zero] using
      (blockSum A B).minimum_le_eval (x := Fin.append x 0)
        (Fin.append_eq_zero_iff.not.2 fun h ↦ hx h.1)
  · simpa [eval_blockSum_intCast_append, hyB, intCast_zero] using
      (blockSum A B).minimum_le_eval (x := Fin.append 0 y)
        (Fin.append_eq_zero_iff.not.2 fun h ↦ hy h.2)
  rw [← Fin.append_castAdd_natAdd (f := z)] at hz ⊢
  rw [eval_blockSum_intCast_append]
  by_cases hu : (fun i ↦ z (Fin.castAdd m i)) = 0
  · have hv : (fun i ↦ z (Fin.natAdd n i)) ≠ 0 := fun hv ↦ hz (Fin.append_eq_zero_iff.2 ⟨hu, hv⟩)
    exact (min_le_right _ _).trans <| (B.minimum_le_eval hv).trans
      (le_add_of_nonneg_left (A.eval_nonneg _))
  · exact (min_le_left _ _).trans <| (A.minimum_le_eval hu).trans
      (le_add_of_nonneg_right (B.eval_nonneg _))

/-- In positive ranks, a concatenated integer vector `(u, v)` is a minimal vector of `A ⊕ B`
exactly when either `u` is a minimal vector of `A`, `v = 0` and `min A ≤ min B`, or `u = 0`, `v`
is a minimal vector of `B` and `min B ≤ min A`. -/
theorem append_mem_minimalVectors_blockSum_iff [NeZero n] [NeZero m] (A : PosDefForm n)
    (B : PosDefForm m) {u : Fin n → ℤ} {v : Fin m → ℤ} :
    Fin.append u v ∈ (blockSum A B).minimalVectors ↔
      u ∈ A.minimalVectors ∧ v = 0 ∧ A.minimum ≤ B.minimum ∨
        u = 0 ∧ v ∈ B.minimalVectors ∧ B.minimum ≤ A.minimum := by
  simp only [mem_minimalVectors_iff, eval_blockSum_intCast_append, minimum_blockSum, ne_eq,
    Fin.append_eq_zero_iff]
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · simp [hu, hv]
  · have := B.minimum_le_eval hv
    simp only [hu, hv, intCast_zero, map_zero, zero_add]
    grind
  · have := A.minimum_le_eval hu
    simp only [hu, hv, intCast_zero, map_zero, add_zero]
    grind
  · have := A.minimum_le_eval hu
    have := B.minimum_le_eval hv
    have := A.minimum_pos
    have := B.minimum_pos
    simp only [hu, hv]
    grind

/-- If two forms have the same minimum, the minimal vectors of their orthogonal sum are the
vectors `(x, 0)` with `x` minimal for `A` and the vectors `(0, y)` with `y` minimal for `B`. -/
theorem minimalVectors_blockSum_of_minimum_eq (A : PosDefForm n) (B : PosDefForm m)
    (h : A.minimum = B.minimum) :
    (blockSum A B).minimalVectors =
      (fun x ↦ Fin.append x 0) '' A.minimalVectors ∪ Fin.append 0 '' B.minimalVectors := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- In rank zero the common minimum is `0`, so `B` has rank zero too.
    obtain rfl : m = 0 := B.minimum_eq_zero_iff.1 (h.symm.trans A.minimum_fin_zero)
    simp [(blockSum A B).minimalVectors_eq_empty_iff.2 (add_zero 0),
      A.minimalVectors_eq_empty_iff.2 rfl,
      B.minimalVectors_eq_empty_iff.2 rfl]
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨fun hm ↦ A.minimum_pos.ne' (h.trans (B.minimum_eq_zero_iff.2 hm))⟩
  ext z
  rw [← Fin.append_castAdd_natAdd (f := z), append_mem_minimalVectors_blockSum_iff]
  simp [h, eq_comm (b := (0 : Fin _ → ℤ)), and_comm]

/-- If `A` has positive rank and `min A < min B`, the minimal vectors of `A ⊕ B` are the vectors
`(x, 0)` with `x` minimal for `A`. -/
theorem minimalVectors_blockSum_of_minimum_lt [NeZero n] (A : PosDefForm n) (B : PosDefForm m)
    (h : A.minimum < B.minimum) :
    (blockSum A B).minimalVectors = (fun x ↦ Fin.append x 0) '' A.minimalVectors := by
  have : NeZero m := ⟨fun hm ↦ (A.minimum_nonneg.trans_lt h).ne' (B.minimum_eq_zero_iff.2 hm)⟩
  ext z
  rw [← Fin.append_castAdd_natAdd (f := z), append_mem_minimalVectors_blockSum_iff]
  simp [h.le, h.not_ge, eq_comm (b := (0 : Fin _ → ℤ)), and_comm]

/-- If `B` has positive rank and `min B < min A`, the minimal vectors of `A ⊕ B` are the vectors
`(0, y)` with `y` minimal for `B`. -/
theorem minimalVectors_blockSum_of_minimum_gt [NeZero m] (A : PosDefForm n) (B : PosDefForm m)
    (h : B.minimum < A.minimum) :
    (blockSum A B).minimalVectors = Fin.append 0 '' B.minimalVectors := by
  have : NeZero n := ⟨fun hn ↦ (B.minimum_nonneg.trans_lt h).ne' (A.minimum_eq_zero_iff.2 hn)⟩
  ext z
  rw [← Fin.append_castAdd_natAdd (f := z), append_mem_minimalVectors_blockSum_iff]
  simp [h.le, h.not_ge, eq_comm (b := (0 : Fin _ → ℤ)), and_comm]

/-- The orthogonal sum `[2] ⊕ [3]` has determinant `6` and takes the value `5` at `(1, 1)`. -/
example :
    (blockSum (smulPos 2 two_pos ⟨1, .one⟩ : PosDefForm 1)
        (smulPos 3 three_pos ⟨1, .one⟩ : PosDefForm 1)).val.det = 6 ∧
      (blockSum (smulPos 2 two_pos ⟨1, .one⟩ : PosDefForm 1)
        (smulPos 3 three_pos ⟨1, .one⟩ : PosDefForm 1)).eval (Fin.append ![1] ![1]) = 5 := by
  refine ⟨?_, ?_⟩
  · rw [det_blockSum, det_smulPos, det_smulPos]
    norm_num
  · rw [eval_blockSum, eval_smulPos, eval_smulPos]
    norm_num [eval_apply]

end PosDefForm

end TauCeti
