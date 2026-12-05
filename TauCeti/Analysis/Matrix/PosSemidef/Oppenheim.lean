/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Oppenheim's inequality

For positive-semidefinite matrices `A` and `B` over `ℝ` or `ℂ`, Oppenheim's inequality bounds the
determinant of the Hadamard (entrywise) product from below:
`det A * ∏ i, B i i ≤ det (A ⊙ B)`. Together with Hadamard's inequality `det B ≤ ∏ i, B i i`,
applied to `B` and to the positive-semidefinite `A ⊙ B` (Schur's product theorem), it gives the
chain `det A * det B ≤ det A * ∏ bᵢᵢ ≤ det (A ⊙ B) ≤ ∏ aᵢᵢ bᵢᵢ`.

## Main results

* `Matrix.PosSemidef.det_mul_prod_diag_le_det_hadamard`: Oppenheim's inequality.
* `TauCeti.det_mul_prod_diag_le_det_hadamard`: the chain of three inequalities.

## Method

Induction on the index type, through `Fintype.induction_empty_option`. For `A` positive definite
on `α ⊕ Unit`, write `A = fromBlocks P u uᴴ d` with Schur complement `s = d - uᴴ P⁻¹ u`, so that
`det A = det P * s`. Lowering the corner `d` to `d - s` leaves a positive-semidefinite matrix,
whose Hadamard product with `B` is positive semidefinite; adding back `s * b` in the corner
raises the determinant to at least `det (P ⊙ Q) * s * b` by
`Matrix.PosSemidef.det_mul_det_le_det_fromBlocks_add`, and the induction hypothesis bounds
`det (P ⊙ Q)` from below.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  Theorem 7.8.6, p. 480, and the chain stated after it, p. 481.
-/

public section

open scoped ComplexOrder MatrixOrder Matrix

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The inductive step of Oppenheim's inequality: from the index type `α` to `α ⊕ Unit`. -/
private theorem det_mul_prod_diag_le_det_hadamard_sum_unit {α : Type*} [Fintype α]
    [DecidableEq α]
    (ih : ∀ {A B : Matrix α α 𝕜}, A.PosSemidef → B.PosSemidef →
      A.det * ∏ i, B i i ≤ (A ⊙ B).det)
    {A B : Matrix (α ⊕ Unit) (α ⊕ Unit) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * ∏ i, B i i ≤ (A ⊙ B).det := by
  by_cases hdet : A.det = 0
  · rw [hdet, zero_mul]
    exact (hA.hadamard hB).det_nonneg
  have hblk {M : Matrix (α ⊕ Unit) (α ⊕ Unit) 𝕜} (hM : M.IsHermitian) :
      ∃ P u D, M = fromBlocks P u uᴴ D :=
    ⟨M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₂, by
      ext (i | i) (j | j) <;> simp [hM.apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂]⟩
  obtain ⟨P, u, D, rfl⟩ := hblk hA.isHermitian
  obtain ⟨Q, v, E, rfl⟩ := hblk hB.isHermitian
  have hP : P.PosDef := by
    simpa only [← toBlocks₁₁_eq_submatrix, toBlocks_fromBlocks₁₁] using
      (hA.posDef_iff_det_ne_zero.2 hdet).submatrix Sum.inl_injective
  cases hP.isUnit.nonempty_invertible
  set S := D - uᴴ * P⁻¹ * u with hS_def
  have hS : S.PosSemidef := (PosDef.fromBlocks₁₁ _ _ hP).1 hA
  have hQ : Q.PosSemidef := by simpa using hB.toBlocks₁₁
  have hE : E.PosSemidef := by simpa using hB.toBlocks₂₂
  -- Lowering the corner of `A` by its Schur complement `S` keeps it positive semidefinite.
  have hA' : (fromBlocks P u uᴴ (D - S)).PosSemidef := by
    rw [PosDef.fromBlocks₁₁ _ _ hP, hS_def, sub_sub_cancel, sub_self]
    exact PosSemidef.zero
  have hhad (D' : Matrix Unit Unit 𝕜) : fromBlocks P u uᴴ D' ⊙ fromBlocks Q v vᴴ E =
      fromBlocks (P ⊙ Q) (u ⊙ v) (u ⊙ v)ᴴ (D' ⊙ E) := by
    ext (i | i) (j | j) <;> simp [mul_comm]
  have hAB := hA'.hadamard hB
  rw [hhad] at hAB
  calc (fromBlocks P u uᴴ D).det * ∏ i, fromBlocks Q v vᴴ E i i
      = P.det * (∏ i, Q i i) * (S ⊙ E).det := by
        rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, Fintype.prod_sum_type]
        simp [det_unique, ← hS_def]
        ring
    _ ≤ (P ⊙ Q).det * (S ⊙ E).det :=
        mul_le_mul_of_nonneg_right (ih hP.posSemidef hQ) (hS.hadamard hE).det_nonneg
    _ ≤ (fromBlocks P u uᴴ D ⊙ fromBlocks Q v vᴴ E).det := by
        rw [hhad, show D ⊙ E = (D - S) ⊙ E + S ⊙ E by rw [← add_hadamard, sub_add_cancel]]
        exact hAB.det_mul_det_le_det_fromBlocks_add (hS.hadamard hE)

/-- Oppenheim's inequality transfers along a reindexing equivalence. -/
private theorem det_mul_prod_diag_le_det_hadamard_of_equiv {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (h : ∀ {A B : Matrix α α 𝕜}, A.PosSemidef → B.PosSemidef →
      A.det * ∏ i, B i i ≤ (A ⊙ B).det)
    {A B : Matrix β β 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * ∏ i, B i i ≤ (A ⊙ B).det := by
  have h' := h (hA.submatrix e) (hB.submatrix e)
  have hprod : ∏ i, B.submatrix e e i i = ∏ j, B j j := e.prod_comp fun j ↦ B j j
  rwa [det_submatrix_equiv_self, hprod, show A.submatrix e e ⊙ B.submatrix e e =
    (A ⊙ B).submatrix e e from rfl, det_submatrix_equiv_self] at h'

/-- **Oppenheim's inequality**: for positive-semidefinite `A` and `B` over `ℝ` or `ℂ`,
`det A * ∏ i, B i i ≤ det (A ⊙ B)`. -/
theorem PosSemidef.det_mul_prod_diag_le_det_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * ∏ i, B i i ≤ (A ⊙ B).det := by
  revert A B
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ [DecidableEq ι] {A B : Matrix ι ι 𝕜},
    A.PosSemidef → B.PosSemidef → A.det * ∏ i, B i i ≤ (A ⊙ B).det) ?_ ?_ ?_ ι
  · intro α β _ e ih _ A B hA hB
    let : Fintype α := Fintype.ofEquiv β e.symm
    classical
    exact det_mul_prod_diag_le_det_hadamard_of_equiv e ih hA hB
  · intro _ A B _ _
    simp
  · intro α _ ih _ A B hA hB
    classical
    exact det_mul_prod_diag_le_det_hadamard_of_equiv (Equiv.optionEquivSumPUnit.{0} α).symm
      (det_mul_prod_diag_le_det_hadamard_sum_unit ih) hA hB

end Matrix

namespace TauCeti

/-- **Oppenheim's inequality, with Schur's and Hadamard's bounds.** For positive-semidefinite
`A`, `B`: `det A det B ≤ det A ∏ bᵢᵢ ≤ det (A ⊙ B) ≤ ∏ aᵢᵢ bᵢᵢ`. -/
theorem det_mul_prod_diag_le_det_hadamard {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * B.det ≤ A.det * ∏ i, B i i ∧ A.det * ∏ i, B i i ≤ (A ⊙ B).det ∧
      (A ⊙ B).det ≤ ∏ i, A i i * B i i :=
  ⟨mul_le_mul_of_nonneg_left hB.det_le_prod_diag hA.det_nonneg,
    hA.det_mul_prod_diag_le_det_hadamard hB, (hA.hadamard hB).det_le_prod_diag⟩

end TauCeti
