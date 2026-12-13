/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block.Sign
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

/-!
# Diagonal characters of sign-block diagonal matrices

Let `ε : ι → ℤˣ` be a sign vector. The diagonal character `Matrix.diagChar w` of the block
diagonal matrix `TauCeti.signBlocks ε a b` is the product of the diagonal characters of its two
blocks, for the restrictions of the weight `w` to the indices of each sign
(`TauCeti.diagChar_signBlocks`).

## Provenance

Adapted from `New.diagChar_signBlocks` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of [lsernau/grh-lean][grh] at
`72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the entries are complex; here they
lie in any commutative division monoid with a zero.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] {ε : ι → ℤˣ}

/-- The diagonal character of a block diagonal matrix is the product of those of its blocks. -/
@[simp]
theorem diagChar_signBlocks {L : Type*} [DivisionCommMonoid L] [Zero L] (w : ι → ℤ)
    (a : Matrix {i // ε i = 1} {i // ε i = 1} L) (b : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} L) :
    diagChar w (signBlocks ε a b) =
      diagChar (fun i : {i // ε i = 1} ↦ w i) a * diagChar (fun i : {i // ¬ε i = 1} ↦ w i) b := by
  rw [diagChar_def, diagChar_def, diagChar_def,
    ← Fintype.prod_subtype_mul_prod_subtype (ε · = 1) fun i ↦ signBlocks ε a b i i ^ w i]
  simp only [signBlocks_apply_pos_pos, signBlocks_apply_neg_neg]

end TauCeti
