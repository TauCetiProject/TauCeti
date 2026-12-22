/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Gram.RCLike
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Blocks

/-!
# Determinant and entry bounds for the indefinite unitary group

The lower-right block determinant controls the size of every entry. This converts
entrywise growth of a group element into decay of its weight in a Poincaré series.

For a form of signs `ε : n → ℤˣ`, with indices in any order, the determinant of the block diagonal
part controls the entries between indices of different signs in the same way
(`Matrix.one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq`).

## References

The bound for signs `ε` is adapted from the proof of `New.DiscreteSeries.norm_dsCoeff_pow_four_le`
in `src/New/Appendix/DiscreteSeries/Localization.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic,
PBC).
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

/-- The squared modulus of the lower-right block determinant bounds one plus the squared
Frobenius norm of the upper-right block. -/
theorem one_add_norm_toBlocks₁₂_sq_le_normSq_det_toBlocks₂₂ (g : indefiniteUnitaryGroup p q ℂ) :
    1 + ‖(g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ).toBlocks₁₂‖ ^ 2 ≤
      Complex.normSq (g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ).toBlocks₂₂.det := by
  have h := (posSemidef_conjTranspose_mul_self
    (matrix g).toBlocks₁₂).one_add_re_trace_le_re_det_one_add
  rw [re_trace_conjTranspose_mul_self, ← conjTranspose_toBlocks₂₂_mul_toBlocks₂₂,
    det_conjTranspose_mul_self, RCLike.ofReal_eq_complex_ofReal, ← Complex.normSq_eq_norm_sq] at h
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h

/-- The squared modulus of the lower-right block determinant bounds one plus the squared
Frobenius norm of the lower-left block. -/
theorem one_add_norm_toBlocks₂₁_sq_le_normSq_det_toBlocks₂₂ (g : indefiniteUnitaryGroup p q ℂ) :
    1 + ‖(g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ).toBlocks₂₁‖ ^ 2 ≤
      Complex.normSq (g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ).toBlocks₂₂.det := by
  have h := (posSemidef_self_mul_conjTranspose
    (matrix g).toBlocks₂₁).one_add_re_trace_le_re_det_one_add
  rw [trace_mul_comm, re_trace_conjTranspose_mul_self, ← toBlocks₂₂_mul_conjTranspose_toBlocks₂₂,
    det_mul_comm, det_conjTranspose_mul_self, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.normSq_eq_norm_sq] at h
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h

/-- The determinant of the lower-right block has squared modulus at least one. -/
theorem one_le_normSq_det_toBlocks₂₂ (g : indefiniteUnitaryGroup p q ℂ) :
    1 ≤ Complex.normSq (g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ).toBlocks₂₂.det :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans
    (one_add_norm_toBlocks₁₂_sq_le_normSq_det_toBlocks₂₂ g)

/-- Every squared entry norm is at most `(card p + card q + 1)` times the squared modulus of the
lower-right block determinant. -/
theorem norm_apply_sq_le_mul_normSq_det_toBlocks₂₂ (g : indefiniteUnitaryGroup p q ℂ)
    (i j : p ⊕ q) :
    ‖(g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ) i j‖ ^ 2 ≤ (Fintype.card p + Fintype.card q + 1 : ℝ) *
      Complex.normSq (g.val : Matrix (p ⊕ q) (p ⊕ q) ℂ).toBlocks₂₂.det := by
  have hB := one_add_norm_toBlocks₁₂_sq_le_normSq_det_toBlocks₂₂ g
  have hC := one_add_norm_toBlocks₂₁_sq_le_normSq_det_toBlocks₂₂ g
  have hfA := frobenius_norm_sq_eq_card_add_of_conjTranspose_mul_self_eq
    (conjTranspose_toBlocks₁₁_mul_toBlocks₁₁ g)
  have hfD := frobenius_norm_sq_eq_card_add_of_conjTranspose_mul_self_eq
    (conjTranspose_toBlocks₂₂_mul_toBlocks₂₂ g)
  -- A block dimension is at most itself times the squared determinant modulus, which is `≥ 1`.
  have hcard (k : ℕ) : (k : ℝ) ≤ k * Complex.normSq (matrix g).toBlocks₂₂.det :=
    le_mul_of_one_le_right (by positivity) (one_le_normSq_det_toBlocks₂₂ g)
  have hp := hcard (Fintype.card p)
  have hq := hcard (Fintype.card q)
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact (norm_apply_sq_le_frobenius_norm_sq (matrix g).toBlocks₁₁ i j).trans
        (by rw [hfA]; nlinarith)
    | inr j =>
      exact (norm_apply_sq_le_frobenius_norm_sq (matrix g).toBlocks₁₂ i j).trans (by nlinarith)
  | inr i =>
    cases j with
    | inl j =>
      exact (norm_apply_sq_le_frobenius_norm_sq (matrix g).toBlocks₂₁ i j).trans (by nlinarith)
    | inr j =>
      exact (norm_apply_sq_le_frobenius_norm_sq (matrix g).toBlocks₂₂ i j).trans
        (by rw [hfD]; nlinarith)

end Frobenius

/-- An entry of the inverse has the same norm as the transposed entry of the original matrix. -/
theorem norm_val_inv_apply (g : indefiniteUnitaryGroup p q ℂ) (i j : p ⊕ q) :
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

namespace Matrix

open scoped Matrix.Norms.Frobenius

/-- **The block diagonal part controls the noncompact part.** Let `A` preserve the Hermitian form of
signs `ε`, with block diagonal part `a` and noncompact part `y`. Then `1 + ‖y‖ ^ 2 ≤ |det a| ^ 2` in
the Frobenius norm, because `aᴴ a = 1 + yᴴ y`. -/
theorem one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq {n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] {ε : n → ℤˣ} {A : Matrix n n 𝕜}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * A = diagonal (fun i ↦ (ε i : 𝕜))) :
    1 + ‖noncompactPart ε A‖ ^ 2 ≤ ‖(compactPart ε A).det‖ ^ 2 := by
  have h := (posSemidef_conjTranspose_mul_self
    (noncompactPart ε A)).one_add_re_trace_le_re_det_one_add
  rwa [re_trace_conjTranspose_mul_self,
    ← conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq ε hA,
    det_conjTranspose_mul_self, RCLike.ofReal_re] at h

end Matrix
