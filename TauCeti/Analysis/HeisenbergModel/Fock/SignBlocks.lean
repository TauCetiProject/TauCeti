/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.Block.Sign

/-!
# The matrices commuting with `diag ε` are the sign-block diagonal matrices

Let `ε : ι → ℤˣ` be a sign vector. The matrices commuting with `diag ε`
(`TauCeti.Fock.blockDiagonalSubalgebra ε`) are the block diagonal matrices
`TauCeti.signBlocks ε a b` for the partition of `ι` into the indices of sign `1` and the others,
and the invertible ones come from the block diagonal homomorphism `TauCeti.signBlocksGL`.

Through these blocks, a function on the invertible elements of
`TauCeti.Fock.blockDiagonalSubalgebra ε` becomes a function of two invertible matrices, one for
each sign. This is how integrals over the maximal compact subgroup `K_ε = U(p) × U(q)` of `U(ε)`
are computed one block at a time.

## Main results

* `TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_exists_signBlocks`: the block diagonal matrices
  are exactly the matrices `signBlocks ε a b`.
* `TauCeti.Fock.exists_signBlocksGL_eq`: an invertible block diagonal matrix is
  `signBlocksGL ε ℂ g` for a pair `g` of invertible blocks.
* `TauCeti.Fock.signBlocksGL_mem_unitaryGroup_iff`: `signBlocksGL ε ℂ g` lies in `U(ε)` exactly
  when both blocks of `g` are unitary.

## Provenance

Adapted from `New.signBlocks_mem_blockDiagAlg` and `New.exists_eq_signBlocks` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). Here the block diagonal matrices are characterized by
an `iff`.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- The matrices commuting with `diag ε` are exactly the block diagonal matrices
`signBlocks ε a b`. -/
theorem mem_blockDiagonalSubalgebra_iff_exists_signBlocks {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔ ∃ a b, signBlocks ε a b = x := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  exact ⟨fun hx ↦ ⟨_, _, signBlocks_toBlock hx⟩,
    fun ⟨a, b, hx⟩ i j hij ↦ hx ▸ signBlocks_apply_of_ne hij⟩

/-- A block diagonal matrix commutes with `diag ε`. -/
@[simp]
theorem signBlocks_mem_blockDiagonalSubalgebra
    (a : Matrix {i // ε i = 1} {i // ε i = 1} ℂ) (b : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} ℂ) :
    signBlocks ε a b ∈ blockDiagonalSubalgebra ε :=
  mem_blockDiagonalSubalgebra_iff_exists_signBlocks.2 ⟨a, b, rfl⟩

/-- An invertible matrix commuting with `diag ε` is the block diagonal matrix of two invertible
blocks. -/
theorem exists_signBlocksGL_eq {g : GL ι ℂ} (hg : (g : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε) :
    ∃ h, signBlocksGL ε ℂ h = g :=
  mem_range_signBlocksGL_iff.2 (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hg)

/-- A block diagonal invertible matrix lies in `U(ε)` exactly when both of its blocks are
unitary. -/
@[simp]
theorem signBlocksGL_mem_unitaryGroup_iff {g : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ} :
    signBlocksGL ε ℂ g ∈ unitaryGroup ε ↔
      (g.1 : Matrix {i // ε i = 1} {i // ε i = 1} ℂ) ∈ unitary (Matrix _ _ ℂ) ∧
        (g.2 : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} ℂ) ∈ unitary (Matrix _ _ ℂ) := by
  -- A matrix commuting with `diag ε` preserves the form `diag ε` exactly when it is unitary.
  have hcomm : Commute (signBlocksGL ε ℂ g : Matrix ι ι ℂ) (signMatrix ε) := by
    rw [coe_signBlocksGL]
    exact mem_blockDiagonalSubalgebra.1 (signBlocks_mem_blockDiagonalSubalgebra _ _)
  rw [← signBlocks_mem_unitary_iff, ← coe_signBlocksGL]
  exact ⟨fun hg ↦ (mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_signMatrix hg).2 hcomm,
    fun hg ↦ mem_unitaryGroupOf_iff.2 ((commute_unitary_iff_star_left_conjugate hg).1 hcomm)⟩

end TauCeti.Fock
