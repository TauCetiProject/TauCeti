/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Block
import TauCeti.Data.Matrix.Block

/-!
# Polynomials at block triangular matrices

A polynomial evaluated at a block upper triangular matrix `fromBlocks A B 0 D` is again block
upper triangular, with its values at `A` and `D` as diagonal blocks
(`Matrix.exists_aeval_fromBlocks_zero₂₁`). This lets functions of a matrix that are defined
through polynomials, such as the primary matrix function, be computed block by block.
-/

public section

open Polynomial

namespace Matrix

variable {R α : Type*} [CommSemiring R] [Semiring α] [Algebra R α]

/-- A polynomial at a block upper triangular matrix is block upper triangular, with the values of
the polynomial at the diagonal blocks on its diagonal. -/
theorem exists_aeval_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m α) (B : Matrix m n α) (D : Matrix n n α) (p : R[X]) :
    ∃ Y, aeval (fromBlocks A B 0 D) p = fromBlocks (aeval A p) Y 0 (aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Y, hY⟩ := hp
    obtain ⟨Y', hY'⟩ := hq
    exact ⟨Y + Y', by rw [map_add, map_add, map_add, hY, hY', fromBlocks_add, add_zero]⟩
  | monomial k c =>
    refine ⟨c • ∑ i ∈ Finset.range k, A ^ i * B * D ^ (k - 1 - i), ?_⟩
    simp only [aeval_monomial, ← Algebra.smul_def, fromBlocks_zero₂₁_pow, fromBlocks_smul,
      smul_zero]

end Matrix
