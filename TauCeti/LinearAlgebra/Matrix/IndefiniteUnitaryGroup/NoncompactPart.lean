/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Ring.Int.Units

/-!
# Compact and noncompact block parts of matrices for a sign assignment

Given a sign assignment `ε : n → α`, every `n × n` matrix `A` splits into its **compact part**
`TauCeti.Matrix.compactPart ε A` (retaining entries `(i, j)` with `ε i = ε j`) and its
**noncompact part** `TauCeti.Matrix.noncompactPart ε A` (retaining entries with `ε i ≠ ε j`).
When `ε : n → ℤˣ` and `A` preserves the diagonal sign form `J = diagonal (fun i ↦ (ε i : R))`
(`Aᴴ * J * A = J`) over a star-ring `R`, the compact and noncompact blocks satisfy
`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`.

## Main definitions and results

* `TauCeti.Matrix.compactPart`, `TauCeti.Matrix.noncompactPart`,
  `TauCeti.Matrix.compactPart_apply`, `TauCeti.Matrix.noncompactPart_apply`: compact and
  noncompact block parts and their entry formulas.
* `TauCeti.Matrix.compactPart_add_noncompactPart`: `compactPart ε A + noncompactPart ε A = A`.
* `TauCeti.Matrix.conjTranspose_compactPart`, `TauCeti.Matrix.conjTranspose_noncompactPart`:
  commutation with `ᴴ`.
* `TauCeti.Matrix.conjTranspose_compactPart_mul_compactPart`:
  `(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `TauCeti.Matrix.noncompactPart` is adapted from
  `New.DiscreteSeries.noncompactPart` in `src/New/Appendix/DiscreteSeries/Localization.lean`,
  generalized to arbitrary sign types and star-rings.
-/

public section

open Matrix

namespace TauCeti.Matrix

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

private lemma intUnit_cast_mul_self [Ring R] (u : ℤˣ) : ((u : ℤ) : R) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma intUnit_cast_eq_neg_of_ne [Ring R] {u v : ℤˣ} (h : u ≠ v) :
    ((u : ℤ) : R) = -((v : ℤ) : R) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all

private lemma intUnit_eq_or_eq {u v w : ℤˣ} (h : v ≠ w) : u = v ∨ u = w := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    rcases Int.units_eq_one_or w with rfl | rfl <;> simp_all

/-- For `A` preserving `J = diagonal (fun i ↦ (ε i : R))` (`Aᴴ * J * A = J`),
`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`. -/
theorem conjTranspose_compactPart_mul_compactPart [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] (ε : n → ℤˣ) {A : Matrix n n R}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : R)) * A = diagonal (fun i ↦ (ε i : R))) :
    (compactPart ε A)ᴴ * compactPart ε A =
      1 + (noncompactPart ε A)ᴴ * noncompactPart ε A := by
  ext i j
  by_cases hij : ε i = ε j
  · have hmul := congrArg (· * (ε j : R)) (congrFun (congrFun hA i) j)
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Finset.sum_mul,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hij, intUnit_cast_mul_self] at hmul
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, ← hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : A k j * (ε j : R) = (ε j : R) * A k j :=
      (Int.cast_commute (ε j : ℤ) (A k j)).symm.eq
    by_cases hk : ε k = ε j
    · simp only [conjTranspose_apply, compactPart_apply, noncompactPart_apply, ne_eq, hij, hk,
        ↓reduceIte, not_true_eq_false, star_zero, zero_mul, sub_zero]
      rw [mul_assoc (star (A k i) * (ε j : R)), hcomm, ← mul_assoc (star (A k i) * (ε j : R)),
        mul_assoc (star (A k i)), intUnit_cast_mul_self, mul_one]
    · simp only [conjTranspose_apply, compactPart_apply, noncompactPart_apply, ne_eq, hij, hk,
        ↓reduceIte, not_false_eq_true, star_zero, zero_mul, zero_sub,
        intUnit_cast_eq_neg_of_ne hk]
      rw [mul_neg, neg_mul, neg_mul, mul_assoc (star (A k i) * (ε j : R)), hcomm,
        ← mul_assoc (star (A k i) * (ε j : R)), mul_assoc (star (A k i)),
        intUnit_cast_mul_self, mul_one]
  · have hne : i ≠ j := fun h ↦ hij (congrArg ε h)
    have hL : ((compactPart ε A)ᴴ * compactPart ε A) i j = 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, compactPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : ε k = ε i <;> simp [hk, hij]
    have hR : ((noncompactPart ε A)ᴴ * noncompactPart ε A) i j = 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, noncompactPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases intUnit_eq_or_eq (u := ε k) hij with hk | hk <;> simp [hk]
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add, hL, hR]

end TauCeti.Matrix
