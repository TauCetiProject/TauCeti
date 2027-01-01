/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Nahm.Datum
import TauCeti.LinearAlgebra.Matrix.Block.Diag
import TauCeti.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.LinearCombination

/-!
# The integral exponent of the formal Nahm series

For a symmetric integral matrix `A` the formal Nahm series has the exponents
`(nᵀ A n + diag(A) ⬝ᵥ n) / 2` at integer tuples `n`. Symmetry of `A` makes the numerator even, so
these are integers for every such matrix, whether or not it is positive definite. This file defines
the exponent and proves the identities that the formal Nahm series rests on.

The definition uses integer division, so it is meaningful only for symmetric `A`. For
`A = !![0, 1; 0, 0]` and `n = (1, 1)` the numerator is `1` and the quotient is rounded to `0`.

## Main definitions

* `TauCeti.formalExponent A n`: the integer `(nᵀ A n + diag(A) ⬝ᵥ n) / 2`.

## Main results

* `TauCeti.two_mul_formalExponent`: twice the exponent is its numerator.
* `TauCeti.intCast_formalExponent`: the exponent is the quadratic exponent of the matrix `A`, the
  vector `diag(A) / 2` and the constant `0`.
* `TauCeti.formalExponent_add_right`: the exponent at a sum of two tuples.
* `TauCeti.formalExponent_single`: the exponent at a multiple of a coordinate vector.
* `TauCeti.formalExponent_sub_left`: the exponent of a difference of two matrices.
* `TauCeti.formalExponent_submatrix`, `TauCeti.formalExponent_fromBlocks`: permutations of the
  coordinates and block diagonal sums. `TauCeti.FormalNahmDatum.formalExponent_reindex` and
  `TauCeti.FormalNahmDatum.formalExponent_blockSum` state them for formal Nahm data.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, (31).
-/

public section

open Matrix

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The exponent `(nᵀ A n + diag(A) ⬝ᵥ n) / 2` of `q` in the formal Nahm series of a symmetric
integral matrix `A`. For symmetric `A` the numerator is even (`two_mul_formalExponent`). -/
def formalExponent (A : Matrix ι ι ℤ) (n : ι → ℤ) : ℤ :=
  (n ⬝ᵥ A *ᵥ n + A.diag ⬝ᵥ n) / 2

theorem formalExponent_def (A : Matrix ι ι ℤ) (n : ι → ℤ) :
    formalExponent A n = (n ⬝ᵥ A *ᵥ n + A.diag ⬝ᵥ n) / 2 :=
  (rfl)

/-- For a symmetric integral matrix, twice the formal exponent is its numerator. -/
theorem two_mul_formalExponent {A : Matrix ι ι ℤ} (hA : A.IsSymm) (n : ι → ℤ) :
    2 * formalExponent A n = n ⬝ᵥ A *ᵥ n + A.diag ⬝ᵥ n := by
  refine Int.mul_ediv_cancel' (even_iff_two_dvd.1 (Int.even_add.2 ?_))
  rw [← hA.even_sum_mul_diag_iff_even_dotProduct_mulVec n, dotProduct_comm]
  simp only [dotProduct, diag_apply]

/-- The formal exponent is the quadratic exponent with matrix `A`, vector `diag(A) / 2` and
constant `0`. -/
theorem intCast_formalExponent {K : Type*} [Field K] [NeZero (2 : K)] {A : Matrix ι ι ℤ}
    (hA : A.IsSymm) (n : ι → ℤ) :
    (formalExponent A n : K) =
      quadraticExponent (A.map (Int.castRingHom K)) (fun i ↦ (A i i : K) / 2) 0
        (Int.castRingHom K ∘ n) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h := congrArg (Int.castRingHom K) (two_mul_formalExponent hA n)
  have hmv : A.map (Int.castRingHom K) *ᵥ (Int.castRingHom K ∘ n) =
      Int.castRingHom K ∘ (A *ᵥ n) :=
    funext fun i ↦ (RingHom.map_mulVec (Int.castRingHom K) A n i).symm
  have hdiag : (fun i ↦ (A i i : K) / 2) ⬝ᵥ (Int.castRingHom K ∘ n) =
      Int.castRingHom K (A.diag ⬝ᵥ n) / 2 := by
    simp only [dotProduct, Function.comp_apply, diag_apply, eq_intCast, Int.cast_sum, Int.cast_mul,
      div_eq_mul_inv, Finset.sum_mul, mul_right_comm]
  rw [quadraticExponent_def, hmv, hdiag, ← RingHom.map_dotProduct]
  rw [map_mul, map_add, map_ofNat, eq_intCast] at h
  field_simp
  linear_combination h

@[simp]
theorem formalExponent_zero_right (A : Matrix ι ι ℤ) : formalExponent A 0 = 0 := by
  simp [formalExponent_def]

@[simp]
theorem formalExponent_zero_left (n : ι → ℤ) : formalExponent 0 n = 0 := by
  simp [formalExponent_def]

/-- The formal exponent of a sum of tuples: the mixed term is the bilinear form of `A`. -/
theorem formalExponent_add_right {A : Matrix ι ι ℤ} (hA : A.IsSymm) (m n : ι → ℤ) :
    formalExponent A (m + n) = formalExponent A m + formalExponent A n + m ⬝ᵥ A *ᵥ n := by
  have h : n ⬝ᵥ A *ᵥ m = m ⬝ᵥ A *ᵥ n := hA.dotProduct_mulVec_comm
  have hmn := two_mul_formalExponent hA (m + n)
  simp only [mulVec_add, dotProduct_add, add_dotProduct] at hmn
  linarith [two_mul_formalExponent hA m, two_mul_formalExponent hA n]

/-- The formal exponent at a multiple of a coordinate vector is a multiple of the diagonal entry. -/
theorem formalExponent_single [DecidableEq ι] (A : Matrix ι ι ℤ) (j : ι) (x : ℤ) :
    formalExponent A (Pi.single j x) = A j j * (x * (x + 1) / 2) := by
  rw [formalExponent_def, ← Int.mul_ediv_assoc _ (even_iff_two_dvd.1 (Int.even_mul_succ_self x))]
  congr 1
  simp
  ring

/-- The formal exponent at a coordinate vector is the diagonal entry. -/
@[simp]
theorem formalExponent_single_one [DecidableEq ι] (A : Matrix ι ι ℤ) (j : ι) :
    formalExponent A (Pi.single j 1) = A j j := by
  simp [formalExponent_single]

/-- The formal exponent of the difference `A - B` for a symmetric matrix `B`. -/
theorem formalExponent_sub_left (A : Matrix ι ι ℤ) {B : Matrix ι ι ℤ} (hB : B.IsSymm)
    (n : ι → ℤ) : formalExponent (A - B) n = formalExponent A n - formalExponent B n := by
  rw [formalExponent_def, formalExponent_def A, ← Int.sub_mul_ediv_left _ _ two_ne_zero,
    two_mul_formalExponent hB, sub_mulVec, dotProduct_sub, diag_sub, sub_dotProduct]
  congr 1
  ring

/-- The formal exponent of the identity matrix is a sum of triangular numbers. -/
theorem formalExponent_one_left [DecidableEq ι] (n : ι → ℕ) :
    formalExponent 1 (fun i ↦ (n i : ℤ)) = ((∑ i, n i * (n i + 1) / 2 : ℕ) : ℤ) := by
  have h : 2 * ∑ i, n i * (n i + 1) / 2 = ∑ i, n i * (n i + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
  have h1 := two_mul_formalExponent (isSymm_one (n := ι) (α := ℤ)) fun i ↦ (n i : ℤ)
  rw [one_mulVec, diag_one] at h1
  have h2 : (2 : ℤ) * ((∑ i, n i * (n i + 1) / 2 : ℕ) : ℤ) =
      (fun i ↦ (n i : ℤ)) ⬝ᵥ (fun i ↦ (n i : ℤ)) + 1 ⬝ᵥ fun i ↦ (n i : ℤ) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, h]
    simp [dotProduct, mul_add, Finset.sum_add_distrib]
  linarith

/-- Simultaneous permutation of the coordinates does not change the formal exponent. -/
theorem formalExponent_submatrix (A : Matrix ι ι ℤ) (e : κ ≃ ι) (n : ι → ℤ) :
    formalExponent (A.submatrix e e) (n ∘ e) = formalExponent A n := by
  simp only [formalExponent_def, diag_submatrix, submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id, comp_equiv_dotProduct_comp_equiv]

/-- The formal exponent of a block diagonal sum is the sum of the two exponents. -/
theorem formalExponent_fromBlocks {A : Matrix ι ι ℤ} (hA : A.IsSymm) (B : Matrix κ κ ℤ)
    (m : ι → ℤ) (n : κ → ℤ) :
    formalExponent (fromBlocks A 0 0 B) (Sum.elim m n) =
      formalExponent A m + formalExponent B n := by
  rw [formalExponent_def, formalExponent_def B, ← Int.mul_add_ediv_left _ _ two_ne_zero,
    two_mul_formalExponent hA, diag_fromBlocks]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    zero_add, sumElim_dotProduct_sumElim]
  congr 1
  ring

/-- Reindexing a formal Nahm datum and the tuple does not change the formal exponent. -/
theorem FormalNahmDatum.formalExponent_reindex (e : ι ≃ κ) (F : FormalNahmDatum ι) (n : ι → ℤ) :
    formalExponent (F.reindex e).A (n ∘ e.symm) = formalExponent F.A n :=
  formalExponent_submatrix F.A e.symm n

/-- The formal exponent of a block sum of formal Nahm data is the sum of the two exponents. -/
theorem FormalNahmDatum.formalExponent_blockSum (F : FormalNahmDatum ι) (F' : FormalNahmDatum κ)
    (m : ι → ℤ) (n : κ → ℤ) :
    formalExponent (F.blockSum F').A (Sum.elim m n) =
      formalExponent F.A m + formalExponent F'.A n :=
  formalExponent_fromBlocks F.isSymm F'.A m n

end TauCeti
