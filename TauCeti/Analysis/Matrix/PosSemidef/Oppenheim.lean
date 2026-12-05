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

* `Matrix.PosSemidef.det_hadamard_mul_det_schur_hadamard_le`: the block step,
  `det (P ⊙ Q) * det (S ⊙ E) ≤ det (A ⊙ B)` with `S` the Schur complement of `P` in `A`.
* `Matrix.PosSemidef.det_mul_prod_diag_le_det_hadamardProduct`: Oppenheim's inequality.
* `TauCeti.det_mul_prod_diag_le_det_hadamard`: the chain of three inequalities.

## Method

Induction on the index type, through `Fintype.induction_empty_option`. For `A` positive definite
on `α ⊕ Unit`, write `A = fromBlocks P u uᴴ d` with Schur complement `s = d - uᴴ P⁻¹ u`, so that
`det A = det P * s`. Lowering the corner `d` to `d - s` leaves a positive-semidefinite matrix,
whose Hadamard product with `B` is positive semidefinite; adding back `s * b` in the corner
raises the determinant to at least `det (P ⊙ Q) * s * b` by
`Matrix.PosSemidef.det_mul_det_le_det_fromBlocks_add`. This block step holds for blocks of any
size (`Matrix.PosSemidef.det_hadamard_mul_det_schur_hadamard_le`); the induction hypothesis bounds
`det (P ⊙ Q)` from below.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  Theorem 7.8.6, p. 480, and the chain stated after it, p. 481.
-/

public section

open scoped ComplexOrder MatrixOrder Matrix

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For positive-semidefinite block matrices `fromBlocks P u uᴴ D` and `fromBlocks Q v vᴴ E` with
`P` positive definite, the determinant of their Hadamard product is at least
`det (P ⊙ Q) * det (S ⊙ E)`, where `S = D - uᴴ P⁻¹ u` is the Schur complement of `P`. -/
theorem PosSemidef.det_hadamard_mul_det_schur_hadamard_le {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {P Q : Matrix m m 𝕜} {u v : Matrix m n 𝕜}
    {D E : Matrix n n 𝕜} (hA : (fromBlocks P u uᴴ D).PosSemidef) (hP : P.PosDef)
    (hB : (fromBlocks Q v vᴴ E).PosSemidef) :
    (P ⊙ Q).det * ((D - uᴴ * P⁻¹ * u) ⊙ E).det ≤
      (fromBlocks P u uᴴ D ⊙ fromBlocks Q v vᴴ E).det := by
  cases hP.isUnit.nonempty_invertible
  have hS : (D - uᴴ * P⁻¹ * u).PosSemidef := (PosDef.fromBlocks₁₁ _ _ hP).1 hA
  have hE : E.PosSemidef := by simpa using hB.toBlocks₂₂
  -- Lowering the corner `D` by the Schur complement keeps the block matrix positive semidefinite.
  have hA' : (fromBlocks P u uᴴ (D - (D - uᴴ * P⁻¹ * u))).PosSemidef := by
    rw [PosDef.fromBlocks₁₁ _ _ hP, sub_sub_cancel, sub_self]
    exact PosSemidef.zero
  have hhad (D' : Matrix n n 𝕜) : fromBlocks P u uᴴ D' ⊙ fromBlocks Q v vᴴ E =
      fromBlocks (P ⊙ Q) (u ⊙ v) (u ⊙ v)ᴴ (D' ⊙ E) := by
    ext (i | i) (j | j) <;> simp [mul_comm]
  have hAB := hA'.hadamard hB
  rw [hhad] at hAB
  rw [hhad, show D ⊙ E = (D - (D - uᴴ * P⁻¹ * u)) ⊙ E + (D - uᴴ * P⁻¹ * u) ⊙ E by
    rw [← add_hadamard, sub_add_cancel]]
  exact hAB.det_mul_det_le_det_fromBlocks_add (hS.hadamard hE)

/-- Oppenheim's inequality is invariant under reindexing both matrices by an equivalence. -/
private theorem det_mul_prod_diag_le_det_hadamard_submatrix_iff {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β) (A B : Matrix β β 𝕜) :
    (A.submatrix e e).det * ∏ i, B.submatrix e e i i ≤
        (A.submatrix e e ⊙ B.submatrix e e).det ↔ A.det * ∏ i, B i i ≤ (A ⊙ B).det := by
  have hprod : ∏ i, B.submatrix e e i i = ∏ j, B j j := e.prod_comp fun j ↦ B j j
  rw [det_submatrix_equiv_self, hprod, show A.submatrix e e ⊙ B.submatrix e e =
    (A ⊙ B).submatrix e e from rfl, det_submatrix_equiv_self]

/-- **Oppenheim's inequality**: for positive-semidefinite `A` and `B` over `ℝ` or `ℂ`,
`det A * ∏ i, B i i ≤ det (A ⊙ B)`. -/
theorem PosSemidef.det_mul_prod_diag_le_det_hadamardProduct {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * ∏ i, B i i ≤ (A ⊙ B).det := by
  revert A B
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ [DecidableEq ι] {A B : Matrix ι ι 𝕜},
    A.PosSemidef → B.PosSemidef → A.det * ∏ i, B i i ≤ (A ⊙ B).det) ?_ ?_ ?_ ι
  · intro α β _ e ih _ A B hA hB
    let : Fintype α := Fintype.ofEquiv β e.symm
    classical
    exact (det_mul_prod_diag_le_det_hadamard_submatrix_iff e A B).1
      (ih (hA.submatrix e) (hB.submatrix e))
  · intro _ A B _ _
    simp
  -- On `α ⊕ Unit`, split off the last diagonal entry through its Schur complement.
  intro α _ ih _ A B hA hB
  classical
  let e := (Equiv.optionEquivSumPUnit.{0} α).symm
  refine (det_mul_prod_diag_le_det_hadamard_submatrix_iff e A B).1 ?_
  have hA₁ := hA.submatrix e
  have hB₁ := hB.submatrix e
  generalize A.submatrix e e = A₁ at hA₁ ⊢
  generalize B.submatrix e e = B₁ at hB₁ ⊢
  by_cases hdet : A₁.det = 0
  · rw [hdet, zero_mul]
    exact (hA₁.hadamard hB₁).det_nonneg
  have hblk {M : Matrix (α ⊕ Unit) (α ⊕ Unit) 𝕜} (hM : M.IsHermitian) :
      ∃ P u D, M = fromBlocks P u uᴴ D :=
    ⟨M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₂, by
      ext (i | i) (j | j) <;>
        simp [hM.apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]⟩
  obtain ⟨P, u, D, rfl⟩ := hblk hA₁.isHermitian
  obtain ⟨Q, v, E, rfl⟩ := hblk hB₁.isHermitian
  have hP : P.PosDef := by
    simpa only [← toBlocks₁₁_eq_submatrix, toBlocks_fromBlocks₁₁] using
      (hA₁.posDef_iff_det_ne_zero.2 hdet).submatrix Sum.inl_injective
  cases hP.isUnit.nonempty_invertible
  have hS : (D - uᴴ * P⁻¹ * u).PosSemidef := (PosDef.fromBlocks₁₁ _ _ hP).1 hA₁
  have hQ : Q.PosSemidef := by simpa using hB₁.toBlocks₁₁
  have hE : E.PosSemidef := by simpa using hB₁.toBlocks₂₂
  calc (fromBlocks P u uᴴ D).det * ∏ i, fromBlocks Q v vᴴ E i i
      = P.det * (∏ i, Q i i) * ((D - uᴴ * P⁻¹ * u) ⊙ E).det := by
        rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, Fintype.prod_sum_type]
        simp [det_unique]
        ring
    _ ≤ (P ⊙ Q).det * ((D - uᴴ * P⁻¹ * u) ⊙ E).det :=
        mul_le_mul_of_nonneg_right (ih hP.posSemidef hQ) (hS.hadamard hE).det_nonneg
    _ ≤ _ := hA₁.det_hadamard_mul_det_schur_hadamard_le hP hB₁

end Matrix

namespace TauCeti

/-- **Oppenheim's inequality, with Schur's and Hadamard's bounds.** For positive-semidefinite
`A`, `B`: `det A det B ≤ det A ∏ bᵢᵢ ≤ det (A ⊙ B) ≤ ∏ aᵢᵢ bᵢᵢ`. -/
theorem det_mul_prod_diag_le_det_hadamard {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * B.det ≤ A.det * ∏ i, B i i ∧ A.det * ∏ i, B i i ≤ (A ⊙ B).det ∧
      (A ⊙ B).det ≤ ∏ i, A i i * B i i :=
  ⟨mul_le_mul_of_nonneg_left hB.det_le_prod_diag hA.det_nonneg,
    hA.det_mul_prod_diag_le_det_hadamardProduct hB, (hA.hadamard hB).det_le_prod_diag⟩

end TauCeti
