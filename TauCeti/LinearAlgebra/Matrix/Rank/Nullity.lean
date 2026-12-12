/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Block.Kernel
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The nullity theorem

Let `M` on `m ⊕ n` by `p ⊕ q` and `N` on `p ⊕ q` by `m ⊕ n` be inverse to each other over a
commutative domain, with the finite index types `m`, `n`, `p` and `q`. The kernel of the corner
`M₁₂` of `M` (rows `m`, columns `q`) is linearly equivalent to the kernel of the complementary
corner `N₁₂` of `N` (rows `p`, columns `n`) (`Matrix.kerToBlocks₁₂Equiv`). So the two corners
have the same nullity.

## Main statements

* `Matrix.rank_toBlocks₁₂_add_card`: the nullity theorem, `rank M₁₂ + |n| = rank N₁₂ + |q|`.

## References

* S. H. Kulkarni, *The null space theorem*, Linear Algebra Appl. 472 (2015), 97–105,
  Theorem 1.1.
* G. Strang, T. Nguyen, *The interplay of ranks of submatrices*, SIAM Rev. 46 (2004), 637–646.
-/

public section

open Module

namespace Matrix

variable {m n p q R : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q] [CommRing R] [IsDomain R]

/-- **The nullity theorem.** Let `M` on `m ⊕ n` by `p ⊕ q` and `N` on `p ⊕ q` by `m ⊕ n` be
inverse to each other over a commutative domain, with the finite index types `m`, `n`, `p` and
`q`. Then the corner `M₁₂` (rows `m`, columns `q`) and the complementary corner `N₁₂` (rows `p`,
columns `n`) have the same nullity: `rank M₁₂ + |n| = rank N₁₂ + |q|`. -/
theorem rank_toBlocks₁₂_add_card (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hMN : M * N = 1) (hNM : N * M = 1) :
    M.toBlocks₁₂.rank + Fintype.card n = N.toBlocks₁₂.rank + Fintype.card q := by
  have h := (kerToBlocks₁₂Equiv M hMN hNM).finrank_eq
  have hM := M.toBlocks₁₂.mulVecLin.finrank_range_add_finrank_ker
  have hN := N.toBlocks₁₂.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at hM hN
  omega

end Matrix
