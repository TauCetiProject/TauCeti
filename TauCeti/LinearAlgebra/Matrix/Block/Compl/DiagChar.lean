/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block.Compl
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

/-!
# Diagonal characters of block diagonal matrices for a predicate

Let `p` be a decidable predicate on `ι`. The diagonal character `Matrix.diagChar w` of the block
diagonal matrix `TauCeti.blockDiagonalCompl p a b` is the product of the diagonal characters of
its two blocks, for the restrictions of the weight `w` to the indices where `p` holds and to the
others (`TauCeti.diagChar_blockDiagonalCompl`).

## Provenance

Adapted from `New.diagChar_signBlocks` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of [lsernau/grh-lean][grh] at
`72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the blocks are the sign blocks of a
sign vector and the entries are complex; here the blocks are those of any decidable predicate and
the entries lie in any commutative division monoid with a zero.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]

/-- The diagonal character of a block diagonal matrix is the product of those of its blocks. -/
@[simp]
theorem diagChar_blockDiagonalCompl {L : Type*} [DivisionCommMonoid L] [Zero L] (w : ι → ℤ)
    (a : Matrix {i // p i} {i // p i} L) (b : Matrix {i // ¬p i} {i // ¬p i} L) :
    diagChar w (blockDiagonalCompl p a b) =
      diagChar (fun i : {i // p i} ↦ w i) a * diagChar (fun i : {i // ¬p i} ↦ w i) b := by
  rw [diagChar_def, diagChar_def, diagChar_def,
    ← Fintype.prod_subtype_mul_prod_subtype p fun i ↦ blockDiagonalCompl p a b i i ^ w i]
  simp only [blockDiagonalCompl_apply_pos_pos, blockDiagonalCompl_apply_neg_neg]

end TauCeti
