/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Gram.Complex
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Blocks

/-!
# Determinant and entry bounds for the indefinite unitary group

The lower-right block determinant controls the size of every entry. This converts
entrywise growth of a group element into decay of its weight in a Poincaré series.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal
open scoped ComplexOrder MatrixOrder

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

private abbrev U (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] :=
  indefiniteUnitaryGroup p q ℂ

private abbrev Mat (p q : Type*) := Matrix p q ℂ
private abbrev BlockMat (p q : Type*) := Matrix (p ⊕ q) (p ⊕ q) ℂ

private abbrev matrix (g : U p q) : BlockMat p q := (g.val : BlockMat p q)

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The squared modulus of the lower-right determinant bounds one plus the squared Frobenius
norm of either off-diagonal block. -/
theorem det_lowerRight_bounds (g : indefiniteUnitaryGroup p q ℂ) :
    let M : Matrix (p ⊕ q) (p ⊕ q) ℂ := g.val
    1 + ‖M.toBlocks₁₂‖ ^ 2 ≤ Complex.normSq M.toBlocks₂₂.det ∧
    1 + ‖M.toBlocks₂₁‖ ^ 2 ≤ Complex.normSq M.toBlocks₂₂.det := by
  dsimp only
  obtain ⟨-, hD, hD'⟩ := block_gram g
  constructor
  · have h := (posSemidef_conjTranspose_mul_self
      (matrix g).toBlocks₁₂).one_add_re_trace_le_re_det_one_add
    rw [re_trace_conjTranspose_mul_self, ← hD, det_conjTranspose_mul_self] at h
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h
  · have h := (posSemidef_self_mul_conjTranspose
      (matrix g).toBlocks₂₁).one_add_re_trace_le_re_det_one_add
    rw [trace_mul_comm, re_trace_conjTranspose_mul_self, ← hD',
      det_mul_comm, det_conjTranspose_mul_self] at h
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h

/-- The determinant of the lower-right block has squared modulus at least one. -/
theorem one_le_det_lowerRight (g : indefiniteUnitaryGroup p q ℂ) :
    let M : Matrix (p ⊕ q) (p ⊕ q) ℂ := g.val
    1 ≤ Complex.normSq M.toBlocks₂₂.det :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (det_lowerRight_bounds g).1

private theorem re_trace_one_add {n : Type*} [Fintype n] [DecidableEq n] (S : Mat n n) :
    (trace (1 + S)).re = (Fintype.card n : ℝ) + S.trace.re := by
  simp [trace_add]

private theorem entry_sq_le_frobenius_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Mat m n) (i : m) (j : n) :
    ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_frobenius_norm M i j) 2

/-- Every squared entry norm is bounded by the lower-right determinant times the matrix size
plus one. -/
theorem entry_sq_le_det_lowerRight (g : indefiniteUnitaryGroup p q ℂ) (i j : p ⊕ q) :
    let M : Matrix (p ⊕ q) (p ⊕ q) ℂ := g.val
    ‖M i j‖ ^ 2 ≤ (Fintype.card p + Fintype.card q + 1 : ℝ) * Complex.normSq M.toBlocks₂₂.det := by
  dsimp only
  obtain ⟨hA, hD, -⟩ := block_gram g
  obtain ⟨hB, hC⟩ := det_lowerRight_bounds g
  have hfA : ‖(matrix g).toBlocks₁₁‖ ^ 2 = (Fintype.card p : ℝ) + ‖(matrix g).toBlocks₂₁‖ ^ 2 := by
    rw [← re_trace_conjTranspose_mul_self, hA, RCLike.re_to_complex, re_trace_one_add,
      ← RCLike.re_to_complex, re_trace_conjTranspose_mul_self]
  have hfD : ‖(matrix g).toBlocks₂₂‖ ^ 2 = (Fintype.card q : ℝ) + ‖(matrix g).toBlocks₁₂‖ ^ 2 := by
    rw [← re_trace_conjTranspose_mul_self, hD, RCLike.re_to_complex, re_trace_one_add,
      ← RCLike.re_to_complex, re_trace_conjTranspose_mul_self]
  have h₁ : 1 ≤ Complex.normSq (matrix g).toBlocks₂₂.det := one_le_det_lowerRight g
  have hp : (Fintype.card p : ℝ) ≤
      (Fintype.card p : ℝ) * Complex.normSq (matrix g).toBlocks₂₂.det :=
    le_mul_of_one_le_right (by positivity) h₁
  have hq : (Fintype.card q : ℝ) ≤
      (Fintype.card q : ℝ) * Complex.normSq (matrix g).toBlocks₂₂.det :=
    le_mul_of_one_le_right (by positivity) h₁
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact (entry_sq_le_frobenius_sq (matrix g).toBlocks₁₁ i j).trans
        (by rw [hfA]; nlinarith)
    | inr j =>
      exact (entry_sq_le_frobenius_sq (matrix g).toBlocks₁₂ i j).trans (by nlinarith)
  | inr i =>
    cases j with
    | inl j =>
      exact (entry_sq_le_frobenius_sq (matrix g).toBlocks₂₁ i j).trans (by nlinarith)
    | inr j =>
      exact (entry_sq_le_frobenius_sq (matrix g).toBlocks₂₂ i j).trans
        (by rw [hfD]; nlinarith)

end Frobenius

/-- An entry of the inverse has the same norm as the transposed entry of the original matrix. -/
theorem norm_inv_entry (g : indefiniteUnitaryGroup p q ℂ) (i j : p ⊕ q) :
    ‖((g⁻¹).val : Matrix (p ⊕ q) (p ⊕ q) ℂ) i j‖ =
      ‖(g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ) j i‖ := by
  let J := indefiniteDiagonal (p) (q) ℂ
  have hJ (k : p ⊕ q) : ‖J k k‖ = 1 := by
    rcases indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one (R := ℂ) k with hk | hk <;>
      simp [J, hk]
  have h : matrix g⁻¹ = J * star (matrix g) * J := by
    rw [matrix, Subgroup.coe_inv, val_inv_of_mem_indefiniteUnitaryGroup g.property]
  have he : (J * star (matrix g) * J) i j = J i i * star (matrix g j i) * J j j := by
    simp [J, indefiniteDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
      star_eq_conjTranspose, conjTranspose_apply, diagonal_apply_eq]
  -- Fold the matrix coercions to match the inverse identity `h`.
  change ‖matrix g⁻¹ i j‖ = ‖matrix g j i‖
  rw [h, he, norm_mul, norm_mul, hJ, hJ]
  simp

end TauCeti.Matrix.indefiniteUnitaryGroup
