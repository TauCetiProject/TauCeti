/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Field
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Integer matrices: clearing denominators and real linear maps

Mathlib writes a rational matrix `A` as the quotient `A.num / A.den` of an integer matrix by a
positive integer (`Matrix.num_div_den`). This file records the cleared form `A.num = A.den • A`,
cast into any division ring of characteristic zero: a single scalar makes a rational matrix
integral. It also transfers an identity `M = c • A` between an integer matrix and a rational one
to the casts into any division ring of characteristic zero, and to symmetry. The denominator of a
product divides the product of the denominators.

An integer matrix with rows `A k` also acts on exponents, by the homomorphism
`TauCeti.latticeMap A : ℤ^ι → ℤ^κ` of finitely supported vectors, and linearly on real vectors, by
its real extension `TauCeti.realLatticeMap A : ℝ^ι → ℝ^κ`.

## Main definitions

* `TauCeti.latticeMap A`: the homomorphism `ℤ^ι → ℤ^κ` of an integer matrix with rows `A k`, on
  finitely supported vectors.
* `TauCeti.realLatticeMap A`: the linear map `ℝ^ι → ℝ^κ` of an integer matrix with rows `A k`.

## Main results

* `Matrix.num_apply_eq_den_mul`: entrywise, `A.num i j = A.den * A i j` in `ℚ`.
* `Matrix.map_num_eq_den_smul_map`: `A.num = A.den • A` in a division ring of characteristic
  zero.
* `Matrix.intCast_det_num`: `det A.num = A.den ^ n * det A` for a rational matrix `A` of size `n`,
  so `det A.num` vanishes exactly when `det A` does (`Matrix.det_num_eq_zero_iff`).
* `Matrix.den_mul_dvd`: `(A * B).den` divides `A.den * B.den`.
* `Matrix.map_intCast_eq_smul_map_of_map_intCast_eq_smul`: `M = c • A` over `ℚ` gives
  `M = c • A` in a division ring of characteristic zero.
* `Matrix.isSymm_of_map_intCast_eq_smul`: an integer matrix that is a scalar multiple of a
  symmetric matrix is symmetric.
* `TauCeti.latticeMap_eq_toLin`: `latticeMap A` is Mathlib's `Matrix.toLin` of `A` for the standard
  bases of the finitely supported vectors.
* `TauCeti.realLatticeMap_eq_mulVecLin`: `realLatticeMap A` is Mathlib's `Matrix.mulVecLin` of the
  real cast of `A`.
* `TauCeti.det_realLatticeMap`: the determinant of `realLatticeMap A` is that of `A`.
* `Matrix.dotProduct_map_intCast_mulVec`: moving the cast of an integer matrix from one factor of a
  dot product to the other.
* `TauCeti.weight_latticeMap`, `TauCeti.sum_mul_realLatticeMap`: the weight for `μ` after either map
  is the weight for the row vector `μ * A` before it.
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

/-- Pairing a cast integer row vector `v` with the image of `x` under the cast of an integer matrix
`A` is pairing the cast of `v * A` with `x`. -/
theorem dotProduct_map_intCast_mulVec {m n R : Type*} [Fintype m] [Fintype n] [NonAssocRing R]
    (v : m → ℤ) (A : Matrix m n ℤ) (x : n → R) :
    (fun i ↦ (v i : R)) ⬝ᵥ (A.map ((↑) : ℤ → R) *ᵥ x) = (fun j ↦ ((v ᵥ* A) j : R)) ⬝ᵥ x := by
  simp only [dotProduct, mulVec, vecMul, map_apply, ← zsmul_eq_mul, Finset.smul_sum,
    Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

end Matrix

namespace TauCeti

open scoped Matrix

variable {ι κ : Type*} [Fintype ι]

/-- The homomorphism `ℤ^ι → ℤ^κ` of the integer matrix with rows `A k`, sending `α` to the vector
of the integers `∑ i, A k i * α i`. Its source and target are the exponent lattices `ι →₀ ℤ` and
`κ →₀ ℤ` of Laurent rings. -/
noncomputable def latticeMap [Finite κ] (A : κ → ι → ℤ) : (ι →₀ ℤ) →+ (κ →₀ ℤ) :=
  letI := Classical.typeDecidableEq ι
  (Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne (Matrix.of A)).toAddMonoidHom

/-- `latticeMap A` is Mathlib's linear map `Matrix.toLin` of the integer matrix with rows `A k`, for
the standard bases of the finitely supported vectors. -/
theorem latticeMap_eq_toLin [Finite κ] [DecidableEq ι] (A : κ → ι → ℤ) :
    latticeMap A = (Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne
      (Matrix.of A)).toAddMonoidHom := by
  rw [latticeMap, Subsingleton.elim (Classical.typeDecidableEq ι) ‹DecidableEq ι›]

@[simp]
theorem latticeMap_apply [Finite κ] (A : κ → ι → ℤ) (α : ι →₀ ℤ) (k : κ) :
    latticeMap A α k = ∑ i, A k i * α i := by
  classical
  have := Fintype.ofFinite κ
  rw [latticeMap_eq_toLin, LinearMap.toAddMonoidHom_coe, Matrix.toLin_basisSingleOne_apply]
  simp [Module.Basis.equivFun_symm_apply, Finsupp.single_apply, Matrix.mulVec, dotProduct]

/-- The weight for `μ` of the image of an exponent under an integer matrix `A` is the weight of the
exponent for the row vector `μ * A`. -/
@[simp]
theorem weight_latticeMap [Fintype κ] (A : κ → ι → ℤ) (μ : κ → ℤ) (α : ι →₀ ℤ) :
    Finsupp.weight μ (latticeMap A α) = Finsupp.weight (μ ᵥ* Matrix.of A) α := by
  simpa [Finsupp.weight_eq_sum, dotProduct, Matrix.mulVec, mul_comm] using
    Matrix.dotProduct_mulVec μ (Matrix.of A) α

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

/-- The weight for `μ` of the image of a point under the real linear map of an integer matrix `A` is
the weight of the point for the row vector `μ * A`. -/
theorem sum_mul_realLatticeMap [Fintype κ] (A : κ → ι → ℤ) (μ : κ → ℤ) (y : ι → ℝ) :
    ∑ k, (μ k : ℝ) * realLatticeMap A y k = ∑ i, ((μ ᵥ* Matrix.of A) i : ℝ) * y i := by
  simpa only [realLatticeMap_eq_mulVecLin, Matrix.mulVecLin_apply, dotProduct] using
    Matrix.dotProduct_map_intCast_mulVec μ (Matrix.of A) y

/-- The determinant of the linear map of a square integer matrix is the determinant of the
matrix. -/
@[simp]
theorem det_realLatticeMap [DecidableEq ι] (A : ι → ι → ℤ) :
    LinearMap.det (realLatticeMap A) = (Matrix.of A).det := by
  rw [realLatticeMap_eq_mulVecLin, Matrix.det_mulVecLin, Int.cast_det]

end TauCeti
