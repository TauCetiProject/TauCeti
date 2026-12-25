/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Bipartite
import TauCeti.LinearAlgebra.Charpoly.CyclicBlock
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Characteristic polynomial of a bipartite skew matrix

The two-step return map on the odd coordinates of `bipartiteSkew M` is `-(Mᵀ * M)`.
The cyclic block formula `Matrix.X_pow_mul_charpoly_fromBlocks_zero₁₁_zero₂₂` thus gives
its characteristic polynomial by substituting `X ^ 2` into that of the negative Gram matrix.

`Matrix.charpoly_bipartiteSkew_eq_prod_iff` transfers a factorization in either direction,
without dividing by any coefficient. Over the reals this relates the moduli of the skew
normal form to the singular values of `M`.
-/

public section

open Polynomial TauCeti

namespace Matrix

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The characteristic polynomial of the interleaved skew matrix of `M` is the characteristic
polynomial of `-(Mᵀ * M)` evaluated at `X ^ 2`. -/
theorem charpoly_bipartiteSkew (M : Matrix (Fin N) (Fin N) R) :
    (bipartiteSkew M).charpoly = expand R 2 (-(Mᵀ * M)).charpoly := by
  rw [← charpoly_reindex (finSumFinInterleaveEquiv N).symm, reindex_apply,
    Equiv.symm_symm, submatrix_bipartiteSkew]
  have h := X_pow_mul_charpoly_fromBlocks_zero₁₁_zero₂₂ M (-Mᵀ)
  rw [charpoly_mul_comm M (-Mᵀ), Matrix.neg_mul] at h
  exact (isRegular_X_pow _).left.eq_iff.mp h

/-- Quadratic factors `X² + dᵢ` for the bipartite skew matrix correspond to linear factors
`X - dᵢ` for the Gram matrix. This also holds in characteristic two and when some of the
`dᵢ` vanish. -/
theorem charpoly_bipartiteSkew_eq_prod_iff (M : Matrix (Fin N) (Fin N) R) (d : Fin N → R) :
    (bipartiteSkew M).charpoly = ∏ i, (X ^ 2 + C (d i)) ↔
      (Mᵀ * M).charpoly = ∏ i, (X - C (d i)) := by
  have hd : expand R 2 (-diagonal d).charpoly = ∏ i, (X ^ 2 + C (d i)) := by
    simp [diagonal_neg, charpoly_diagonal]
  rw [charpoly_bipartiteSkew, ← hd, expand_inj (by decide), ← charpoly_diagonal]
  -- Negating both matrices does not change whether their characteristic polynomials agree.
  rw [charpoly_neg, charpoly_neg, (isUnit_neg_one.pow _).mul_right_inj]
  have hinv : Function.Involutive (fun p : R[X] ↦ p.comp (-X)) := comp_neg_X_comp_neg_X
  exact hinv.injective.eq_iff

/-- Consecutive skew blocks with upper-right entries `ε i` contribute factors `X² + εᵢ²`. -/
theorem charpoly_bipartiteSkew_diagonal (ε : Fin N → R) :
    (bipartiteSkew (diagonal ε)).charpoly = ∏ i, (X ^ 2 + C (ε i ^ 2)) := by
  rw [charpoly_bipartiteSkew_eq_prod_iff, diagonal_transpose, diagonal_mul_diagonal,
    charpoly_diagonal]
  simp only [sq]

end Matrix
