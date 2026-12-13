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
    ∃ h, signBlocksGL ε ℂ h = g := by
  obtain ⟨a, b, hab⟩ := mem_blockDiagonalSubalgebra_iff_exists_signBlocks.1 hg
  let g' := (Equiv.reindexGL (Equiv.sumCompl (ε · = 1)) ℂ).symm g
  have hg' : (g' : Matrix _ _ ℂ) = fromBlocks a 0 0 b := by
    rw [← (reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1))).injective.eq_iff,
      ← signBlocks_def, hab]
    simp [g']
  obtain ⟨h, hh⟩ := (mem_range_fromBlocksGL_iff (g := g')).2 (by rw [hg']; simp)
  have hblocks := congrArg Units.val hh
  rw [coe_fromBlocksGL, hg', fromBlocks_inj] at hblocks
  refine ⟨h, Units.ext ?_⟩
  rw [coe_signBlocksGL, hblocks.1, hblocks.2.2.2, hab]

end TauCeti.Fock
