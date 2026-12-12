/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectra of block triangular and block diagonal matrices

Over a commutative ring, a block upper triangular matrix `fromBlocks A B 0 D` is invertible
exactly when both diagonal blocks are (`Matrix.isUnit_fromBlocks_zero₂₁`). Applied to
`algebraMap R _ x - fromBlocks A B 0 D`, this computes the spectrum.

## Main results

* `Matrix.spectrum_fromBlocks_zero₂₁`: the spectrum of `fromBlocks A B 0 D` is the union of the
  spectra of `A` and `D`. In particular the spectrum of a block diagonal matrix
  `fromBlocks A 0 0 D` is the union of the spectra of its blocks.
* `Matrix.spectrum_blockDiagonal_subset`: the spectrum of a finite block diagonal matrix is
  contained in the union of the spectra of its blocks, also over a noncommutative ring.
-/

public section

namespace Matrix

variable {R S m n : Type*} [CommSemiring R] [CommRing S] [Algebra R S] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The spectrum of a block upper triangular matrix `fromBlocks A B 0 D` over a commutative ring
is the union of the spectra of its diagonal blocks `A` and `D`. -/
theorem spectrum_fromBlocks_zero₂₁ (A : Matrix m m S) (B : Matrix m n S) (D : Matrix n n S) :
    spectrum R (fromBlocks A B 0 D) = spectrum R A ∪ spectrum R D := by
  ext x
  have h : algebraMap R (Matrix (m ⊕ n) (m ⊕ n) S) x - fromBlocks A B 0 D =
      fromBlocks (algebraMap R _ x - A) (-B) 0 (algebraMap R _ x - D) := by
    simp only [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul, smul_zero,
      sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, zero_add, add_zero]
  simp only [spectrum.mem_iff, Set.mem_union, h, isUnit_fromBlocks_zero₂₁, not_and_or]

/-- The spectrum of a finite block diagonal matrix is contained in the union of the block
spectra. -/
theorem spectrum_blockDiagonal_subset {R S m ι : Type*} [CommSemiring R] [Ring S] [Algebra R S]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι] (A : ι → Matrix m m S) :
    spectrum R (blockDiagonal A) ⊆ ⋃ j, spectrum R (A j) := by
  rw [← Pi.spectrum_eq]
  intro x hx
  rw [spectrum.mem_iff] at hx ⊢
  intro hu
  apply hx
  simpa only [blockDiagonalRingHom_apply, Algebra.algebraMap_eq_smul_one, blockDiagonal_sub,
    blockDiagonal_smul, blockDiagonal_one] using hu.map (blockDiagonalRingHom m ι S)

end Matrix
