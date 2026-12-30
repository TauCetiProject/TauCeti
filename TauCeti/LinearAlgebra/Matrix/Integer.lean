/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Data.Rat.BoundedDen
import Mathlib.Algebra.BigOperators.Field

/-!
# Integer matrices: clearing denominators and real linear maps

Mathlib writes a rational matrix `A` as the quotient `A.num / A.den` of an integer matrix by a
positive integer (`Matrix.num_div_den`). This file records the cleared form `A.num = A.den • A`,
cast into any division ring of characteristic zero: a single scalar makes a rational matrix
integral. It also transfers an identity `M = c • A` between an integer matrix and a rational one
to the casts into any division ring of characteristic zero, and to symmetry. The denominator of a
product divides the product of the denominators, and a bounded set contains the entries of only
finitely many rational matrices of bounded denominator.

An integer matrix with rows `A k` also acts linearly on real vectors, by the map
`TauCeti.realLatticeMap A : ℝ^ι → ℝ^κ`, the real extension of the homomorphism `ℤ^ι → ℤ^κ` of `A`.

## Main definitions

* `TauCeti.realLatticeMap A`: the linear map `ℝ^ι → ℝ^κ` of an integer matrix with rows `A k`.

## Main results

* `Matrix.num_apply_eq_den_mul`: entrywise, `A.num i j = A.den * A i j` in `ℚ`.
* `Matrix.map_num_eq_den_smul_map`: `A.num = A.den • A` in a division ring of characteristic
  zero.
* `Matrix.intCast_det_num`: `det A.num = A.den ^ n * det A` for a rational matrix `A` of size `n`,
  so `det A.num` vanishes exactly when `det A` does (`Matrix.det_num_eq_zero_iff`).
* `Matrix.den_mul_dvd`: `(A * B).den` divides `A.den * B.den`.
* `Bornology.IsBounded.finite_setOf_matrix_den_le`: only finitely many rational matrices have
  denominator at most `N` and all entries in a given bounded set.
* `Matrix.map_intCast_eq_smul_map_of_map_intCast_eq_smul`: `M = c • A` over `ℚ` gives
  `M = c • A` in a division ring of characteristic zero.
* `Matrix.isSymm_of_map_intCast_eq_smul`: an integer matrix that is a scalar multiple of a
  symmetric matrix is symmetric.
* `TauCeti.realLatticeMap_eq_mulVecLin`: `realLatticeMap A` is Mathlib's `Matrix.mulVecLin` of the
  real cast of `A`.
* `TauCeti.det_realLatticeMap`: the determinant of `realLatticeMap A` is that of `A`.
-/

public section

namespace Matrix

variable {m n : Type*}

/-- An identity `M = c • A` between an integer matrix and a rational one holds after casting into
any division ring of characteristic zero. -/
theorem map_intCast_eq_smul_map_of_map_intCast_eq_smul {R : Type*} [DivisionRing R] [CharZero R]
    {M : Matrix m n ℤ} {A : Matrix m n ℚ} {c : ℚ} (h : M.map ((↑) : ℤ → ℚ) = c • A) :
    M.map ((↑) : ℤ → R) = (c : R) • A.map ((↑) : ℚ → R) := by
  ext i j
  simpa using congrArg ((↑) : ℚ → R) (congrFun₂ h i j)

/-- An integer matrix `M` with `M = c • A` for a symmetric matrix `A` over a ring of
characteristic zero is symmetric. -/
theorem isSymm_of_map_intCast_eq_smul {R : Type*} [NonAssocRing R] [CharZero R] {M : Matrix n n ℤ}
    {A : Matrix n n R} {c : R} (hA : A.IsSymm) (h : M.map ((↑) : ℤ → R) = c • A) : M.IsSymm :=
  (isSymm_map_iff Int.cast_injective).1 (h ▸ hA.smul c)

variable [Fintype m] [Fintype n]

/-- Entrywise, the numerator of a rational matrix is its denominator times the matrix:
`A.num i j = A.den * A i j`. -/
theorem num_apply_eq_den_mul (A : Matrix m n ℚ) (i : m) (j : n) :
    (A.num i j : ℚ) = A.den * A i j := by
  rw [← A.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 A.den_ne_zero)]

/-- The denominator of an entry of a rational matrix is at most the denominator of the matrix. -/
theorem den_apply_le (A : Matrix m n ℚ) (i : m) (j : n) : (A i j).den ≤ A.den :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero A.den_ne_zero) (den_dvd_iff.1 dvd_rfl i j)

/-- The denominator of a product of rational matrices divides the product of the denominators. -/
theorem den_mul_dvd {l : Type*} [Fintype l] (A : Matrix l m ℚ) (B : Matrix m n ℚ) :
    (A * B).den ∣ A.den * B.den := by
  refine den_dvd_iff.2 fun i j ↦ ?_
  have h : (A * B) i j = (A.num * B.num) i j / (A.den * B.den : ℕ) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.cast_mul, Nat.cast_mul, ← div_mul_div_comm, num_div_den, num_div_den]
  rw [h]
  exact_mod_cast Rat.den_dvd ((A.num * B.num) i j) (A.den * B.den : ℕ)

/-- The denominator of a product of rational matrices is at most the product of the
denominators. -/
theorem den_mul_le {l : Type*} [Fintype l] (A : Matrix l m ℚ) (B : Matrix m n ℚ) :
    (A * B).den ≤ A.den * B.den :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero A.den_ne_zero B.den_ne_zero)) (den_mul_dvd A B)

/-- A bounded set in a normed division algebra over `ℝ` contains the entries of only finitely many
rational matrices of denominator at most `N`. -/
theorem _root_.Bornology.IsBounded.finite_setOf_matrix_den_le {K : Type*} [NormedDivisionRing K]
    [NormedAlgebra ℝ K] {s : Set K} (hs : Bornology.IsBounded s) (N : ℕ) :
    {A : Matrix m n ℚ | A.den ≤ N ∧ ∀ i j, (A i j : K) ∈ s}.Finite :=
  (Set.Finite.pi fun _ : m ↦ Set.Finite.pi fun _ : n ↦ hs.finite_setOf_rat_den_le N).subset
    fun A hA i _ j _ ↦ ⟨(den_apply_le A i j).trans hA.1, hA.2 i j⟩

/-- **Clearing the denominators of a rational matrix.** The integer matrix `A.num` is
`A.den • A`, cast into any division ring of characteristic zero. -/
theorem map_num_eq_den_smul_map {R : Type*} [DivisionRing R] [CharZero R] (A : Matrix m n ℚ) :
    A.num.map ((↑) : ℤ → R) = (A.den : R) • A.map ((↑) : ℚ → R) := by
  ext i j
  simpa using congrArg ((↑) : ℚ → R) (A.num_apply_eq_den_mul i j)

/-- The determinant of the numerator of a rational square matrix `A` of size `n` is
`A.den ^ n * det A`. -/
theorem intCast_det_num [DecidableEq n] (A : Matrix n n ℚ) :
    (A.num.det : ℚ) = A.den ^ Fintype.card n * A.det := by
  rw [Int.cast_det, map_num_eq_den_smul_map, det_smul]
  simp

/-- The numerator of a rational square matrix is singular exactly when the matrix is. -/
@[simp]
theorem det_num_eq_zero_iff [DecidableEq n] {A : Matrix n n ℚ} : A.num.det = 0 ↔ A.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), intCast_det_num, mul_eq_zero_iff_left
    (pow_ne_zero _ (Nat.cast_ne_zero.2 A.den_ne_zero))]

end Matrix

namespace TauCeti

variable {ι κ : Type*} [Fintype ι]

/-- The linear map `ℝ^ι → ℝ^κ` of the integer matrix with rows `A k`, sending `y` to the vector
of the weights `∑ i, A k i * y i`. It is the real extension of the homomorphism `ℤ^ι → ℤ^κ` of the
same matrix. -/
noncomputable def realLatticeMap (A : κ → ι → ℤ) : (ι → ℝ) →ₗ[ℝ] κ → ℝ :=
  ((Matrix.of A).map ((↑) : ℤ → ℝ)).mulVecLin

/-- `realLatticeMap A` is Mathlib's linear map `Matrix.mulVecLin` of the real cast of the integer
matrix with rows `A k`. -/
theorem realLatticeMap_eq_mulVecLin (A : κ → ι → ℤ) :
    realLatticeMap A = ((Matrix.of A).map ((↑) : ℤ → ℝ)).mulVecLin :=
  (rfl)

@[simp]
theorem realLatticeMap_apply (A : κ → ι → ℤ) (y : ι → ℝ) (k : κ) :
    realLatticeMap A y k = ∑ i, (A k i : ℝ) * y i := by
  simp [realLatticeMap_eq_mulVecLin, Matrix.mulVec, dotProduct]

/-- The determinant of the linear map of a square integer matrix is the determinant of the
matrix. -/
@[simp]
theorem det_realLatticeMap [DecidableEq ι] (A : ι → ι → ℤ) :
    LinearMap.det (realLatticeMap A) = (Matrix.of A).det := by
  rw [realLatticeMap_eq_mulVecLin, Matrix.det_mulVecLin, Int.cast_det]

end TauCeti
