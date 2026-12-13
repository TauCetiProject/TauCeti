/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.Block.Compl

/-!
# The matrices commuting with `diag ε` are the sign-block diagonal matrices

Let `ε : ι → ℤˣ` be a sign vector. The matrices commuting with `diag ε`
(`TauCeti.Fock.blockDiagonalSubalgebra ε`) are the block diagonal matrices
`TauCeti.blockDiagonalCompl (ε · = 1) a b` for the partition of `ι` into the indices of sign `1`
and the others, and the invertible ones come from the block diagonal homomorphism
`TauCeti.blockDiagonalComplGL`.

Through these blocks, a function on the invertible elements of
`TauCeti.Fock.blockDiagonalSubalgebra ε` becomes a function of two invertible matrices, one for
each sign. This is how integrals over the maximal compact subgroup `K_ε = U(p) × U(q)` of `U(ε)`
are computed one block at a time.

## Main results

* `TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_exists_blockDiagonalCompl`: the block diagonal
  matrices are exactly the matrices `blockDiagonalCompl (ε · = 1) a b`.
* `TauCeti.Fock.exists_blockDiagonalComplGL_eq`: an invertible block diagonal matrix is
  `blockDiagonalComplGL (ε · = 1) ℂ g` for a pair `g` of invertible blocks.
* `TauCeti.Fock.blockDiagonalComplGL_mem_unitaryGroup_iff`: `blockDiagonalComplGL (ε · = 1) ℂ g`
  lies in `U(ε)` exactly when both blocks of `g` are unitary.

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

/-- The entries of a matrix commuting with `diag ε` vanish at indices `i, j` of which exactly one
has sign `1`. -/
private theorem mem_blockDiagonalSubalgebra_iff_apply_eq_zero_of_not_iff {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔ ∀ i j, ¬(ε i = 1 ↔ ε j = 1) → x i j = 0 := by
  -- Two signs are equal exactly when both or neither of them are `1`.
  have key (u v : ℤˣ) : (u = 1 ↔ v = 1) ↔ u = v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide
  simp only [mem_blockDiagonalSubalgebra_iff_apply_eq_zero, key]

/-- The matrices commuting with `diag ε` are exactly the block diagonal matrices
`blockDiagonalCompl (ε · = 1) a b`. -/
theorem mem_blockDiagonalSubalgebra_iff_exists_blockDiagonalCompl {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔ ∃ a b, blockDiagonalCompl (ε · = 1) a b = x := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero_of_not_iff]
  exact ⟨fun hx ↦ ⟨_, _, blockDiagonalCompl_toBlock hx⟩,
    fun ⟨a, b, hx⟩ i j hij ↦ hx ▸ blockDiagonalCompl_apply_of_not_iff hij⟩

/-- A block diagonal matrix commutes with `diag ε`. -/
@[simp]
theorem blockDiagonalCompl_mem_blockDiagonalSubalgebra
    (a : Matrix {i // ε i = 1} {i // ε i = 1} ℂ) (b : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} ℂ) :
    blockDiagonalCompl (ε · = 1) a b ∈ blockDiagonalSubalgebra ε :=
  mem_blockDiagonalSubalgebra_iff_exists_blockDiagonalCompl.2 ⟨a, b, rfl⟩

/-- An invertible matrix commuting with `diag ε` is the block diagonal matrix of two invertible
blocks. -/
theorem exists_blockDiagonalComplGL_eq {g : GL ι ℂ}
    (hg : (g : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε) :
    ∃ h, blockDiagonalComplGL (ε · = 1) ℂ h = g :=
  mem_range_blockDiagonalComplGL_iff.2
    (mem_blockDiagonalSubalgebra_iff_apply_eq_zero_of_not_iff.1 hg)

/-- A block diagonal invertible matrix lies in `U(ε)` exactly when both of its blocks are
unitary. -/
@[simp]
theorem blockDiagonalComplGL_mem_unitaryGroup_iff
    {g : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ} :
    blockDiagonalComplGL (ε · = 1) ℂ g ∈ unitaryGroup ε ↔
      (g.1 : Matrix {i // ε i = 1} {i // ε i = 1} ℂ) ∈ unitary (Matrix _ _ ℂ) ∧
        (g.2 : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} ℂ) ∈ unitary (Matrix _ _ ℂ) := by
  -- A matrix commuting with `diag ε` preserves the form `diag ε` exactly when it is unitary.
  have hcomm : Commute (blockDiagonalComplGL (ε · = 1) ℂ g : Matrix ι ι ℂ) (signMatrix ε) := by
    rw [coe_blockDiagonalComplGL]
    exact mem_blockDiagonalSubalgebra.1 (blockDiagonalCompl_mem_blockDiagonalSubalgebra _ _)
  rw [← blockDiagonalCompl_mem_unitary_iff, ← coe_blockDiagonalComplGL]
  exact ⟨fun hg ↦ (mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_signMatrix hg).2 hcomm,
    fun hg ↦ mem_unitaryGroupOf_iff.2 ((commute_unitary_iff_star_left_conjugate hg).1 hcomm)⟩

end TauCeti.Fock
