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
* `Matrix.spectrum_fromBlocks_zero₂₁_subset`: a set containing the spectra of both diagonal
  blocks also contains the spectrum of the block upper triangular matrix, over any ring.
* `Matrix.spectrum_blockDiagonal_subset`: the spectrum of a finite block diagonal matrix is
  contained in the union of the spectra of its blocks, also over a noncommutative ring.
* `Matrix.spectrum_neg_fromBlocks_zero₁₁_zero₂₂`: a block matrix `fromBlocks 0 B C 0` with zero
  diagonal blocks has the same spectrum as its negative, over any ring.
-/

public section

namespace Matrix

variable {R S m n : Type*} [CommSemiring R] [CommRing S] [Algebra R S] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

private theorem algebraMap_sub_fromBlocks_zero₂₁ {R S : Type*} [CommSemiring R]
    [Ring S] [Algebra R S] (x : R) (A : Matrix m m S) (B : Matrix m n S)
    (D : Matrix n n S) :
    algebraMap R (Matrix (m ⊕ n) (m ⊕ n) S) x - fromBlocks A B 0 D =
      fromBlocks (algebraMap R _ x - A) (-B) 0 (algebraMap R _ x - D) := by
  simp only [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul, smul_zero,
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, zero_add, add_zero]

/-- The spectrum of a block upper triangular matrix `fromBlocks A B 0 D` over a commutative ring
is the union of the spectra of its diagonal blocks `A` and `D`. -/
theorem spectrum_fromBlocks_zero₂₁ (A : Matrix m m S) (B : Matrix m n S) (D : Matrix n n S) :
    spectrum R (fromBlocks A B 0 D) = spectrum R A ∪ spectrum R D := by
  ext x
  simp only [spectrum.mem_iff, Set.mem_union, algebraMap_sub_fromBlocks_zero₂₁,
    isUnit_fromBlocks_zero₂₁, not_and_or]

/-- Over any ring, the spectrum of an upper block triangular matrix lies in any set
containing the spectra of both diagonal blocks. -/
theorem spectrum_fromBlocks_zero₂₁_subset {R S : Type*} [CommSemiring R] [Ring S]
    [Algebra R S] {A : Matrix m m S} {D : Matrix n n S} (B : Matrix m n S)
    {s : Set R} (hA : spectrum R A ⊆ s) (hD : spectrum R D ⊆ s) :
    spectrum R (fromBlocks A B 0 D) ⊆ s := by
  intro x hx
  by_contra hs
  obtain ⟨U, hU⟩ := spectrum.notMem_iff.mp
    (show x ∉ spectrum R A from fun ha => hs (hA ha))
  obtain ⟨V, hV⟩ := spectrum.notMem_iff.mp
    (show x ∉ spectrum R D from fun hd => hs (hD hd))
  apply spectrum.mem_iff.mp hx
  rw [algebraMap_sub_fromBlocks_zero₂₁, ← hU, ← hV]
  refine isUnit_iff_exists.mpr
    ⟨fromBlocks U⁻¹.val (U⁻¹.val * B * V⁻¹.val) 0 V⁻¹.val, ?_, ?_⟩
  · simp [fromBlocks_multiply, ← Matrix.mul_assoc]
  · simp [fromBlocks_multiply, Matrix.mul_assoc]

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

/-- A block matrix with zero diagonal blocks has the same spectrum as its negative: conjugation by
`fromBlocks 1 0 0 (-1)`, which is its own inverse, negates it. -/
theorem spectrum_neg_fromBlocks_zero₁₁_zero₂₂ {R S : Type*} [CommSemiring R] [Ring S]
    [Algebra R S] (B : Matrix n m S) (C : Matrix m n S) :
    spectrum R (-fromBlocks 0 B C 0) = spectrum R (fromBlocks 0 B C 0) := by
  have hu : (fromBlocks 1 0 0 (-1) : Matrix (n ⊕ m) (n ⊕ m) S) * fromBlocks 1 0 0 (-1) = 1 := by
    simp [fromBlocks_multiply]
  let u : (Matrix (n ⊕ m) (n ⊕ m) S)ˣ := ⟨_, _, hu, hu⟩
  have h : -fromBlocks 0 B C 0 = u.val * fromBlocks 0 B C 0 * u⁻¹.val := by
    simp [u, fromBlocks_multiply, fromBlocks_neg]
  rw [h, spectrum.units_conjugate]

end Matrix
