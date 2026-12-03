/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Fischer's and Hadamard's determinant inequalities for positive semidefinite matrices

Over `𝕜` with `[RCLike 𝕜]` (`ℝ` or `ℂ`, ordered by `ComplexOrder`), this file derives block,
principal-minor, and diagonal Hadamard determinant inequalities for positive semidefinite matrices
from `Matrix.PosSemidef.det_fromBlocks_le` (`TauCeti.Analysis.Matrix.PosSemidef.Determinant`),
together with their norm forms:

* `Matrix.PosSemidef.det_le_det_toBlocks` and `Matrix.PosSemidef.norm_det_le_norm_det_toBlocks`:
  for a `2 × 2` block positive semidefinite matrix `z`,
  `z.det ≤ z.toBlocks₁₁.det * z.toBlocks₂₂.det` and
  `‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖`.
* `Matrix.PosSemidef.det_toSquareBlockProp_le_mul` and
  `Matrix.PosSemidef.norm_det_toSquareBlockProp_le_mul`: Fischer's principal-minor inequality for a
  disjoint union of index predicates `r ↔ p ∨ q`.
* `Matrix.PosSemidef.det_le_prod_diag` and `Matrix.PosSemidef.norm_det_le_prod_norm_diag`:
  Hadamard's inequality `z.det ≤ ∏ i, z i i` and `‖z.det‖ ≤ ∏ i, ‖z i i‖` for any finite index
  type `n`.

## Provenance

Adapted from `New.fischer_det_inequality`, `New.fischer_inequality`, and
`New.hadamard_det_inequality` in `grh/src/Lib/General/LinearAlgebra/MinorProducts.lean` of
https://github.com/lsernau/grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `ℂ` and `Fin k` to arbitrary `[RCLike 𝕜]` and
arbitrary finite index types `n`, reusing `Matrix.PosSemidef.det_fromBlocks_le`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 7.8.5 (Fischer's inequality) and Theorem 7.8.1 (Hadamard's inequality).
-/

public section

namespace Matrix.PosSemidef

open Matrix
open scoped ComplexOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Fischer's inequality** for a `2 × 2` block positive semidefinite matrix over `ℝ` or `ℂ`:
`z.det ≤ z.toBlocks₁₁.det * z.toBlocks₂₂.det`. -/
theorem det_le_det_toBlocks {z : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hz : z.PosSemidef) :
    z.det ≤ z.toBlocks₁₁.det * z.toBlocks₂₂.det := by
  have hblk : fromBlocks z.toBlocks₁₁ z.toBlocks₁₂ z.toBlocks₁₂ᴴ z.toBlocks₂₂ = z := by
    ext (i | i) (j | j) <;>
      simp [hz.isHermitian.apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
  rw [← hblk] at hz ⊢
  exact hz.det_fromBlocks_le

/-- **Fischer's inequality** for principal submatrices: if `r` is the disjoint union of `p` and `q`,
then `(z.toSquareBlockProp r).det ≤ (z.toSquareBlockProp p).det * (z.toSquareBlockProp q).det`
for any positive semidefinite matrix `z` over `ℝ` or `ℂ`. -/
theorem det_toSquareBlockProp_le_mul {z : Matrix n n 𝕜} (hz : z.PosSemidef)
    {p q r : n → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hdisj : ∀ i : n, p i → ¬q i) (hunion : ∀ i : n, r i ↔ p i ∨ q i) :
    (z.toSquareBlockProp r).det ≤
      (z.toSquareBlockProp p).det * (z.toSquareBlockProp q).det := by
  let σ : {i // r i} ≃ {i // p i} ⊕ {i // q i} :=
    (Equiv.subtypeEquivRight hunion).trans
      (subtypeOrEquiv p q (Pi.disjoint_iff.mpr fun i ↦ by simpa using hdisj i))
  have hre : (reindex σ σ (z.toSquareBlockProp r)).PosSemidef := hz.submatrix _
  have h1 : (reindex σ σ (z.toSquareBlockProp r)).toBlocks₁₁ = z.toSquareBlockProp p := by
    ext i j; simp [σ, Matrix.toBlocks₁₁, toSquareBlockProp, subtypeOrEquiv_symm_inl]
  have h2 : (reindex σ σ (z.toSquareBlockProp r)).toBlocks₂₂ = z.toSquareBlockProp q := by
    ext i j; simp [σ, Matrix.toBlocks₂₂, toSquareBlockProp, subtypeOrEquiv_symm_inr]
  rw [← det_reindex_self σ (z.toSquareBlockProp r), ← h1, ← h2]
  exact hre.det_le_det_toBlocks

/-- **Hadamard's determinant inequality** for positive semidefinite matrices over `ℝ` or `ℂ`:
`z.det ≤ ∏ i, z i i`. -/
theorem det_le_prod_diag {z : Matrix n n 𝕜} (hz : z.PosSemidef) :
    z.det ≤ ∏ i : n, z i i := by
  suffices ∀ {k : ℕ} {w : Matrix (Fin k) (Fin k) 𝕜}, w.PosSemidef →
      w.det ≤ ∏ i : Fin k, w i i by
    let e := Fintype.equivFin n
    have h := this (hz.submatrix e.symm)
    rw [det_submatrix_equiv_self] at h
    exact h.trans_eq (Equiv.prod_comp e.symm fun i ↦ z i i)
  intro k
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    let w' : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) 𝕜 :=
      w.submatrix finSumFinEquiv finSumFinEquiv
    have hlast : w'.toBlocks₂₂.det = w (Fin.last k) (Fin.last k) := det_unique _
    calc w.det = w'.det := (det_submatrix_equiv_self finSumFinEquiv w).symm
      _ ≤ w'.toBlocks₁₁.det * w'.toBlocks₂₂.det :=
        (hw.submatrix finSumFinEquiv).det_le_det_toBlocks
      _ ≤ (∏ i : Fin k, w i.castSucc i.castSucc) * w (Fin.last k) (Fin.last k) := by
        rw [hlast]
        exact mul_le_mul_of_nonneg_right (ih (hw.submatrix Fin.castSucc)) hw.diag_nonneg
      _ = ∏ i : Fin (k + 1), w i i := (Fin.prod_univ_castSucc fun i ↦ w i i).symm

/-- Norm form of `Matrix.PosSemidef.det_le_det_toBlocks`:
`‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖`. -/
theorem norm_det_le_norm_det_toBlocks {z : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_mul,
    RCLike.norm_of_nonneg' hz.det_nonneg,
    RCLike.norm_of_nonneg' hz.toBlocks₁₁.det_nonneg,
    RCLike.norm_of_nonneg' hz.toBlocks₂₂.det_nonneg]
  exact hz.det_le_det_toBlocks

/-- Norm form of `Matrix.PosSemidef.det_toSquareBlockProp_le_mul`:
`‖(z.toSquareBlockProp r).det‖ ≤ ‖(z.toSquareBlockProp p).det‖ * ‖(z.toSquareBlockProp q).det‖`. -/
theorem norm_det_toSquareBlockProp_le_mul {z : Matrix n n 𝕜} (hz : z.PosSemidef)
    {p q r : n → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hdisj : ∀ i : n, p i → ¬q i) (hunion : ∀ i : n, r i ↔ p i ∨ q i) :
    ‖(z.toSquareBlockProp r).det‖ ≤
      ‖(z.toSquareBlockProp p).det‖ * ‖(z.toSquareBlockProp q).det‖ := by
  have hsub (s : n → Prop) : (z.toSquareBlockProp s).PosSemidef := hz.submatrix Subtype.val
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_mul,
    RCLike.norm_of_nonneg' (hsub r).det_nonneg,
    RCLike.norm_of_nonneg' (hsub p).det_nonneg,
    RCLike.norm_of_nonneg' (hsub q).det_nonneg]
  exact hz.det_toSquareBlockProp_le_mul hdisj hunion

/-- Norm form of `Matrix.PosSemidef.det_le_prod_diag`:
`‖z.det‖ ≤ ∏ i, ‖z i i‖`. -/
theorem norm_det_le_prod_norm_diag {z : Matrix n n 𝕜} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i : n, ‖z i i‖ := by
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_prod,
    RCLike.norm_of_nonneg' hz.det_nonneg]
  simpa only [RCLike.norm_of_nonneg' hz.diag_nonneg] using hz.det_le_prod_diag

end Matrix.PosSemidef
