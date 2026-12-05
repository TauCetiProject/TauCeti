/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Compact and noncompact block parts of matrices for a sign assignment

Given a sign assignment `ε : n → α`, every `n × n` matrix `A` splits into its **compact part**
`Matrix.compactPart ε A` (retaining entries `(i, j)` with `ε i = ε j`) and its
**noncompact part** `Matrix.noncompactPart ε A` (retaining entries with `ε i ≠ ε j`).
When `ε : n → ℤˣ` and `A` preserves the diagonal sign form `J = diagonal (fun i ↦ (ε i : R))`
(`Aᴴ * J * A = J`) over a star-ring `R`, the compact and noncompact blocks satisfy
`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`.

## Main definitions and results

* `Matrix.compactPart`, `Matrix.noncompactPart`,
  `Matrix.compactPart_apply`, `Matrix.noncompactPart_apply`: compact and
  noncompact block parts and their entry formulas.
* `Matrix.compactPart_add_noncompactPart`: `compactPart ε A + noncompactPart ε A = A`.
* `Matrix.conjTranspose_compactPart`, `Matrix.conjTranspose_noncompactPart`:
  commutation with `ᴴ`.
* `Matrix.compactPart_add`, `Matrix.compactPart_smul`,
  `Matrix.compactPart_compactPart`, `Matrix.compactPart_noncompactPart` and their
  `noncompactPart` counterparts: additivity, idempotence and complementarity.
* `Matrix.conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq`:
  `(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`.
* `Matrix.diagonal_units_coe_mul_self`: the sign matrix `J = diagonal (fun i ↦ (ε i : R))`
  satisfies `J * J = 1`.
* `Matrix.mul_diagonal_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul_eq`: over a
  commutative star-ring, `Aᴴ * J * A = J` implies `A * J * Aᴴ = J`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `Matrix.noncompactPart` is adapted from
  `New.DiscreteSeries.noncompactPart` in `src/New/Appendix/DiscreteSeries/Localization.lean`,
  generalized to arbitrary sign types and star-rings.
-/

public section

open Matrix

namespace Matrix

variable {n α R : Type*} [DecidableEq α]

/-- The **compact part** of `A` for `ε : n → α`: entries `(i, j)` with `ε i = ε j`. -/
def compactPart [Zero R] (ε : n → α) (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if ε i = ε j then A i j else 0

/-- The **noncompact part** of `A` for `ε : n → α`: entries `(i, j)` with `ε i ≠ ε j`. -/
def noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if ε i ≠ ε j then A i j else 0

/-- Entry formula for `compactPart`. -/
@[simp] theorem compactPart_apply [Zero R] (ε : n → α) (A : Matrix n n R) (i j : n) :
    compactPart ε A i j = if ε i = ε j then A i j else 0 := by rfl

/-- Entry formula for `noncompactPart`. -/
@[simp] theorem noncompactPart_apply [Zero R] (ε : n → α) (A : Matrix n n R) (i j : n) :
    noncompactPart ε A i j = if ε i ≠ ε j then A i j else 0 := by rfl

/-- Every matrix is the sum of its compact and noncompact parts. -/
theorem compactPart_add_noncompactPart [AddZeroClass R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε A + noncompactPart ε A = A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- Conjugate transpose commutes with `compactPart`. -/
@[simp] theorem conjTranspose_compactPart [AddMonoid R] [StarAddMonoid R] (ε : n → α)
    (A : Matrix n n R) : (compactPart ε A)ᴴ = compactPart ε Aᴴ := by
  ext i j; by_cases h : ε i = ε j <;> simp [h, eq_comm]

/-- Conjugate transpose commutes with `noncompactPart`. -/
@[simp] theorem conjTranspose_noncompactPart [AddMonoid R] [StarAddMonoid R] (ε : n → α)
    (A : Matrix n n R) : (noncompactPart ε A)ᴴ = noncompactPart ε Aᴴ := by
  ext i j; by_cases h : ε i = ε j <;> simp [h, eq_comm]

/-- The compact part of `0` is `0`. -/
@[simp] theorem compactPart_zero [Zero R] (ε : n → α) : compactPart ε (0 : Matrix n n R) = 0 := by
  ext i j; simp

/-- The noncompact part of `0` is `0`. -/
@[simp] theorem noncompactPart_zero [Zero R] (ε : n → α) :
    noncompactPart ε (0 : Matrix n n R) = 0 := by
  ext i j; simp

/-- The identity matrix is its own compact part. -/
@[simp] theorem compactPart_one [DecidableEq n] [Zero R] [One R] (ε : n → α) :
    compactPart ε (1 : Matrix n n R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- The noncompact part of the identity matrix is `0`. -/
@[simp] theorem noncompactPart_one [DecidableEq n] [Zero R] [One R] (ε : n → α) :
    noncompactPart ε (1 : Matrix n n R) = 0 := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- `compactPart` is additive. -/
theorem compactPart_add [AddZeroClass R] (ε : n → α) (A B : Matrix n n R) :
    compactPart ε (A + B) = compactPart ε A + compactPart ε B := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `noncompactPart` is additive. -/
theorem noncompactPart_add [AddZeroClass R] (ε : n → α) (A B : Matrix n n R) :
    noncompactPart ε (A + B) = noncompactPart ε A + noncompactPart ε B := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `compactPart` commutes with scalar multiplication. -/
theorem compactPart_smul {S : Type*} [Zero R] [SMulZeroClass S R] (ε : n → α) (c : S)
    (A : Matrix n n R) : compactPart ε (c • A) = c • compactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `noncompactPart` commutes with scalar multiplication. -/
theorem noncompactPart_smul {S : Type*} [Zero R] [SMulZeroClass S R] (ε : n → α) (c : S)
    (A : Matrix n n R) : noncompactPart ε (c • A) = c • noncompactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `compactPart` is idempotent. -/
@[simp] theorem compactPart_compactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε (compactPart ε A) = compactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `noncompactPart` is idempotent. -/
@[simp] theorem noncompactPart_noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    noncompactPart ε (noncompactPart ε A) = noncompactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- The compact part of a noncompact part vanishes. -/
@[simp] theorem compactPart_noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε (noncompactPart ε A) = 0 := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- The noncompact part of a compact part vanishes. -/
@[simp] theorem noncompactPart_compactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    noncompactPart ε (compactPart ε A) = 0 := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- For `A` preserving `J = diagonal (fun i ↦ (ε i : R))` (`Aᴴ * J * A = J`),
`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`. -/
theorem conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq
    [Fintype n] [DecidableEq n] [Ring R] [StarRing R] (ε : n → ℤˣ) {A : Matrix n n R}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : R)) * A = diagonal (fun i ↦ (ε i : R))) :
    (compactPart ε A)ᴴ * compactPart ε A =
      1 + (noncompactPart ε A)ᴴ * noncompactPart ε A := by
  -- Each sign squares to one, so it cancels when it appears twice in a product.
  have hsq (u : ℤˣ) : ((u : ℤ) : R) * (u : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.isUnit_mul_self u.isUnit, Int.cast_one]
  have hcancel (u : ℤˣ) (a b : R) : a * (u : ℤ) * b * (u : ℤ) = a * b := by
    rw [mul_assoc a, (Int.cast_commute (u : ℤ) b).eq, mul_assoc, mul_assoc, hsq, mul_one]
  ext i j
  by_cases hij : ε i = ε j
  · -- Multiply the `(i, j)` entry of `hA` by `ε j`: the summand for `k` becomes the compact term
    -- when `ε k = ε j` and minus the noncompact term when `ε k = -ε j`.
    have hmul := congrArg (· * (ε j : R)) (congrFun (congrFun hA i) j)
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Finset.sum_mul,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hij, hsq] at hmul
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, ← hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ε k = ε j
    · simp [hij, hk, hcancel]
    · simp [hij, Int.units_ne_iff_eq_neg.1 hk, hcancel]
  · have hne : i ≠ j := fun h ↦ hij (congrArg ε h)
    have hL : ((compactPart ε A)ᴴ * compactPart ε A) i j = 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, compactPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : ε k = ε i <;> simp [hk, hij]
    -- No sign differs from both of the two distinct signs `ε i` and `ε j`.
    have hR : ((noncompactPart ε A)ᴴ * noncompactPart ε A) i j = 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, noncompactPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : ε k = ε i
      · simp [hki]
      by_cases hkj : ε k = ε j
      · simp [hkj]
      exact absurd (neg_injective ((Int.units_ne_iff_eq_neg.1 hki).symm.trans
        (Int.units_ne_iff_eq_neg.1 hkj))) hij
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add, hL, hR]

/-- The sign matrix `J = diagonal (fun i ↦ (ε i : R))` for `ε : n → ℤˣ` satisfies `J * J = 1`. -/
theorem diagonal_units_coe_mul_self [Fintype n] [DecidableEq n] [Ring R] (ε : n → ℤˣ) :
    diagonal (fun i ↦ (ε i : R)) * diagonal (fun i ↦ (ε i : R)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rw [← Int.cast_mul, Int.isUnit_mul_self (ε i).isUnit, Int.cast_one]

/-- Over a commutative ring with a `Star` operation, if `A` preserves the sign form
`J = diagonal (fun i ↦ (ε i : R))` (`Aᴴ * J * A = J`), then also `A * J * Aᴴ = J`. -/
theorem mul_diagonal_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul_eq
    [Fintype n] [DecidableEq n] [CommRing R] [Star R] (ε : n → ℤˣ) {A : Matrix n n R}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : R)) * A = diagonal (fun i ↦ (ε i : R))) :
    A * diagonal (fun i ↦ (ε i : R)) * Aᴴ = diagonal (fun i ↦ (ε i : R)) := by
  have hJJ := diagonal_units_coe_mul_self (R := R) ε
  -- `J * Aᴴ * J` is a left inverse of `A`, hence also a right inverse.
  have h : A * (diagonal (fun i ↦ (ε i : R)) * Aᴴ * diagonal (fun i ↦ (ε i : R))) = 1 :=
    mul_eq_one_comm.mp <| by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, hJJ]
  calc A * diagonal (fun i ↦ (ε i : R)) * Aᴴ
      = A * (diagonal (fun i ↦ (ε i : R)) * Aᴴ * diagonal (fun i ↦ (ε i : R))) *
          diagonal (fun i ↦ (ε i : R)) := by
        simp only [Matrix.mul_assoc, hJJ, Matrix.mul_one]
    _ = diagonal (fun i ↦ (ε i : R)) := by rw [h, Matrix.one_mul]

end Matrix
