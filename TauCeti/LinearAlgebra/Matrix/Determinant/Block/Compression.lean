/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinants of products of blocks as determinants of full matrices

For predicates `p` and `q` on the indices, the product of the `(p, q)` block of `A` and the `(q, p)`
block of `B` is a square matrix on the indices satisfying `p`. With `P` and `Q` the diagonal
projections on the indices satisfying `p` and `q`, its determinant is the determinant of the matrix
`1 - P + P A Q B P` on all indices.

## Main results

* `Matrix.det_toBlock_mul_toBlock_eq`: this formula.

## References

The formula is a step of the proof of `New.principalMinor_conj_fromBlocks` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- The determinant of the product of the `(p, q)` block of `A` and the `(q, p)` block of `B` is
that of `1 - P + P A Q B P`, for `P` and `Q` the diagonal projections on the indices satisfying `p`
and `q`. -/
theorem det_toBlock_mul_toBlock_eq (A : Matrix m n R) (B : Matrix n m R) (p : m → Prop)
    [DecidablePred p] (q : n → Prop) [DecidablePred q] :
    (A.toBlock p q * B.toBlock q p).det =
      (1 - diagonal (fun i ↦ if p i then (1 : R) else 0) +
        diagonal (fun i ↦ if p i then (1 : R) else 0) * A *
          diagonal (fun i ↦ if q i then (1 : R) else 0) * B *
            diagonal (fun i ↦ if p i then (1 : R) else 0)).det := by
  set N := 1 - diagonal (fun i ↦ if p i then (1 : R) else 0) +
    diagonal (fun i ↦ if p i then (1 : R) else 0) * A *
      diagonal (fun i ↦ if q i then (1 : R) else 0) * B *
        diagonal (fun i ↦ if p i then (1 : R) else 0) with hN
  have h_entry (i j : m) : N i j =
      (if i = j ∧ ¬p i then 1 else 0) + if p i ∧ p j then
        ∑ c : {c // q c}, A i c * B c j else 0 := by
    have h_sum : ∑ c : {c // q c}, A i c * B c j =
        ∑ c, A i c * (if q c then 1 else 0) * B c j := by
      refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun c hc ↦ ?_) fun c ↦ ?_
      · have : ¬q c := fun h ↦ hc ⟨⟨c, h⟩, by simp⟩
        simp [this]
      · simp [c.property]
    rw [h_sum, hN, Matrix.add_apply, mul_diagonal, Matrix.mul_apply, Matrix.sub_apply]
    simp only [mul_diagonal, diagonal_mul, Matrix.one_apply, diagonal_apply]
    congr 1
    · by_cases hij : i = j <;> by_cases hi : p i <;> simp [hij, hi] <;> simp_all
    · by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj]
  rw [N.twoBlockTriangular_det p fun i hi j hj ↦ by
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [h_entry, hi, hij]]
  have h_one : N.toBlock (¬p ·) (¬p ·) = 1 := by
    ext i j
    simp [h_entry, i.property, Matrix.one_apply, Subtype.ext_iff]
  have h_mul : N.toBlock p p = A.toBlock p q * B.toBlock q p := by
    ext i j
    simp [h_entry, i.property, j.property, Matrix.mul_apply]
  rw [h_one, h_mul, det_one, mul_one]

end Matrix
