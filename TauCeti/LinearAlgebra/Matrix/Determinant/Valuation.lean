/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.BigOperators.WithZero
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.NumberTheory.Padics.PadicNumbers

/-!
# Determinants of matrices with valuation-dominant diagonals

Let `v` be a valuation on a commutative ring and `M` a square matrix indexed by a finite linear
order. Suppose that in every column the diagonal entry has valuation at least that of every
entry above it, and strictly larger than that of every entry below it. Then the valuation of the
determinant is the product of the valuations of the diagonal entries. In additive language for
a rational matrix: if the nonzero diagonal entry of each column is no more divisible by `p` than
the nonzero entries above it, and strictly less divisible than those below it, then
`v_p (det M) = ∑ j, v_p (M j j)`, and in particular `det M ≠ 0`.

The proof is the Leibniz expansion. Every term has valuation at most `∏ j, v (M j j)`, so if
this product is `0` then so is `v M.det`. Otherwise the identity permutation contributes
`∏ j, M j j`, and every other permutation `σ` moves some index `j` strictly upward, `j < σ j`, so
its product `∏ j, M (σ j) j` uses the entry `M (σ j) j` below the diagonal of column `j`. Since
the other diagonal valuations are nonzero, its valuation is strictly smaller than
`∏ j, v (M j j)`, and the ultrametric inequality shows that the identity term determines the
valuation of the sum.

Equivalently, for a valuation on a field and a matrix with nonzero diagonal entries, after
dividing each column by its diagonal entry the matrix is integral and upper unitriangular modulo
the maximal ideal of the valuation. This is the criterion by which
F. Brown proves the invertibility of the matrices of the level-lowering coaction on the Hoffman
elements `ζ^m(k)`, `k` a word in `2` and `3`: there `p = 2`, and the column minima come from the
dyadic valuations of Zagier's coefficients `TauCeti.MultipleZeta.zagierCoeff`.

A common special case asks for nonzero diagonal entries of `p`-adic valuation at most `0`,
minimal in their columns, and entries below the diagonal which are zero or of valuation at least
`1`; these hypotheses imply the ones of `Matrix.det_ne_zero_of_padicValRat`. Since Mathlib's
`padicValRat p 0 = 0`, the `p`-adic statements quantify over the nonzero entries only, and
require nonzero diagonal entries: otherwise `!![0, 1; 0, 1]` would pass. A zero-size matrix has
determinant `1` and satisfies every hypothesis.

For an upper triangular matrix the determinant is the product of the diagonal entries, so its
valuation is determined by theirs without any dominance.

## Main results

* `Matrix.valuation_det_eq_prod_diag_of_col`: column form. If `v (M i j) ≤ v (M j j)` for
  `i < j` and `v (M i j) < v (M j j)` for `j < i`, then `v M.det = ∏ j, v (M j j)`.
* `Matrix.valuation_det_eq_prod_diag_of_row`: the row form, with strict inequality to the right
  of the diagonal.
* `Matrix.valuation_det_of_isUpperTriangular`: if `M` is upper triangular with diagonal entries of
  valuations `exp (a i)`, then `v M.det = exp (∑ i, a i)`.
* `Matrix.det_ne_zero_of_valuation_col`, `Matrix.det_ne_zero_of_valuation_row`: in the column
  and row forms, nonzero diagonal valuations give a nonzero determinant.
* `Matrix.padicValuation_det_eq_prod_diag`, `Matrix.det_ne_zero_of_padicValRat`,
  `Matrix.padicValRat_det_eq_sum_diag`: the `p`-adic criterion for rational matrices, and the
  valuation of the determinant.

## References

* F. Brown, *Mixed Tate motives over `ℤ`*, Ann. of Math. 175 (2012), 949–976, Lemma 7.1 and
  Theorem 7.3.
-/

public section

open Equiv Finset
open scoped WithZero

namespace Matrix

variable {R Γ₀ n : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
  [Fintype n] [DecidableEq n] [LinearOrder n]

/-- **Valuation of a determinant with a dominant diagonal, column form.** If the diagonal entry of
each column has valuation at least that of every entry above it, and strictly larger than that of
every entry below it, then the valuation of the determinant is the product of the diagonal
valuations. -/
theorem valuation_det_eq_prod_diag_of_col (M : Matrix n n R) (v : Valuation R Γ₀)
    (hle : ∀ i j, i < j → v (M i j) ≤ v (M j j)) (hlt : ∀ i j, j < i → v (M i j) < v (M j j)) :
    v M.det = ∏ j, v (M j j) := by
  have hcol (i j : n) : v (M i j) ≤ v (M j j) := by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [hle i j h, le_rfl, (hlt i j h).le]
  have hterm (σ : Perm n) : v (Perm.sign σ • ∏ j, M (σ j) j) = ∏ j, v (M (σ j) j) := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, map_prod]
  have hprod (σ : Perm n) : ∏ j, v (M (σ j) j) ≤ ∏ j, v (M j j) :=
    prod_le_prod fun j _ => hcol _ _
  rw [det_apply]
  by_cases h0 : ∏ j, v (M j j) = 0
  · rw [h0, ← nonpos_iff_eq_zero]
    exact v.map_sum_le fun σ _ => (hterm σ).trans_le ((hprod σ).trans h0.le)
  rw [v.map_sum_eq_of_lt (mem_univ 1) fun σ hσ => ?_, hterm]
  · simp
  rw [hterm, hterm]
  obtain ⟨j, hj⟩ := Perm.exists_lt_apply_of_ne_one (by simpa using hσ)
  have hpos : 0 < ∏ i ∈ univ.erase j, v (M i i) :=
    pos_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (prod_ne_zero_iff.1 h0) i (mem_univ i))
  simp only [Perm.one_apply]
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => v (M i i)) (mem_univ j)]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hlt _ _ hj)
    (prod_le_prod fun i _ => hcol _ _) zero_le hpos

/-- **Valuation of a determinant with a dominant diagonal, row form.** If the diagonal entry of
each row has valuation at least that of every entry to its left, and strictly larger than that of
every entry to its right, then the valuation of the determinant is the product of the diagonal
valuations. -/
theorem valuation_det_eq_prod_diag_of_row (M : Matrix n n R) (v : Valuation R Γ₀)
    (hle : ∀ i j, j < i → v (M i j) ≤ v (M i i)) (hlt : ∀ i j, i < j → v (M i j) < v (M i i)) :
    v M.det = ∏ i, v (M i i) := by
  simpa only [det_transpose, transpose_apply] using
    valuation_det_eq_prod_diag_of_col Mᵀ v (fun i j h => hle j i h) fun i j h => hlt j i h

/-- **Valuation of a triangular determinant.** If the diagonal entries of an upper triangular matrix
have valuations `exp (a i)`, then its determinant has valuation `exp (∑ i, a i)`. -/
theorem valuation_det_of_isUpperTriangular {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {v : Valuation R Γᵐ⁰} {M : Matrix n n R} (hM : M.IsUpperTriangular)
    {a : n → Γ} (ha : ∀ i, v (M i i) = WithZero.exp (a i)) :
    v M.det = WithZero.exp (∑ i, a i) := by
  simp only [det_of_isUpperTriangular hM, map_prod, ha, WithZero.exp_sum]

/-- **Nonvanishing of a determinant with a dominant diagonal.** In the column form of
`Matrix.valuation_det_eq_prod_diag_of_col`, if moreover no diagonal entry has valuation zero, then
the determinant is nonzero. -/
theorem det_ne_zero_of_valuation_col (M : Matrix n n R) (v : Valuation R Γ₀)
    (hdiag : ∀ j, v (M j j) ≠ 0) (hle : ∀ i j, i < j → v (M i j) ≤ v (M j j))
    (hlt : ∀ i j, j < i → v (M i j) < v (M j j)) : M.det ≠ 0 := by
  intro h
  have := M.valuation_det_eq_prod_diag_of_col v hle hlt
  rw [h, v.map_zero, eq_comm, prod_eq_zero_iff] at this
  obtain ⟨j, -, hj⟩ := this
  exact hdiag j hj

/-- **Nonvanishing of a determinant with a dominant diagonal, row form.** In the row form of
`Matrix.valuation_det_eq_prod_diag_of_row`, if moreover no diagonal entry has valuation zero, then
the determinant is nonzero. -/
theorem det_ne_zero_of_valuation_row (M : Matrix n n R) (v : Valuation R Γ₀)
    (hdiag : ∀ i, v (M i i) ≠ 0) (hle : ∀ i j, j < i → v (M i j) ≤ v (M i i))
    (hlt : ∀ i j, i < j → v (M i j) < v (M i i)) : M.det ≠ 0 := by
  simpa only [det_transpose] using
    det_ne_zero_of_valuation_col Mᵀ v hdiag (fun i j h => hle j i h) fun i j h => hlt j i h

/-! ### The `p`-adic criterion -/

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- **The multiplicative `p`-adic valuation of a determinant with a dominant diagonal.** Let `M`
be a square rational matrix with nonzero diagonal entries such that the diagonal entry of each
column has `p`-adic valuation at most that of every nonzero entry above it, and strictly less than
that of every nonzero entry below it. Then `Rat.padicValuation p M.det` is the product of the
valuations of the diagonal entries. -/
theorem padicValuation_det_eq_prod_diag {M : Matrix n n ℚ} (hdiag : ∀ j, M j j ≠ 0)
    (hle : ∀ i j, i < j → M i j ≠ 0 → padicValRat p (M j j) ≤ padicValRat p (M i j))
    (hlt : ∀ i j, j < i → M i j ≠ 0 → padicValRat p (M j j) < padicValRat p (M i j)) :
    Rat.padicValuation p M.det = ∏ j, Rat.padicValuation p (M j j) := by
  refine M.valuation_det_eq_prod_diag_of_col _ (fun i j h => ?_) fun i j h => ?_
  · rcases eq_or_ne (M i j) 0 with h0 | h0
    · simp [h0]
    · exact (Rat.padicValuation_le_padicValuation_iff h0 (hdiag j)).2 (hle i j h h0)
  · rcases eq_or_ne (M i j) 0 with h0 | h0
    · simpa [h0, pos_iff_ne_zero] using hdiag j
    · exact (Rat.padicValuation_lt_padicValuation_iff h0 (hdiag j)).2 (hlt i j h h0)

/-- **The `p`-adic determinant criterion.** Under the hypotheses of
`Matrix.padicValuation_det_eq_prod_diag`, `det M ≠ 0`. -/
theorem det_ne_zero_of_padicValRat {M : Matrix n n ℚ} (hdiag : ∀ j, M j j ≠ 0)
    (hle : ∀ i j, i < j → M i j ≠ 0 → padicValRat p (M j j) ≤ padicValRat p (M i j))
    (hlt : ∀ i j, j < i → M i j ≠ 0 → padicValRat p (M j j) < padicValRat p (M i j)) :
    M.det ≠ 0 := by
  rw [← (Rat.padicValuation p).ne_zero_iff, padicValuation_det_eq_prod_diag hdiag hle hlt,
    prod_ne_zero_iff]
  exact fun j _ => (Rat.padicValuation p).ne_zero_iff.2 (hdiag j)

/-- **The `p`-adic valuation of a determinant with a dominant diagonal.** Under the hypotheses of
`Matrix.padicValuation_det_eq_prod_diag`, the `p`-adic valuation of `det M` is the sum of those of
the diagonal entries. -/
theorem padicValRat_det_eq_sum_diag {M : Matrix n n ℚ} (hdiag : ∀ j, M j j ≠ 0)
    (hle : ∀ i j, i < j → M i j ≠ 0 → padicValRat p (M j j) ≤ padicValRat p (M i j))
    (hlt : ∀ i j, j < i → M i j ≠ 0 → padicValRat p (M j j) < padicValRat p (M i j)) :
    padicValRat p M.det = ∑ j, padicValRat p (M j j) := by
  have hv := padicValuation_det_eq_prod_diag hdiag hle hlt
  simp only [Rat.padicValuation_of_ne_zero (det_ne_zero_of_padicValRat hdiag hle hlt),
    Rat.padicValuation_of_ne_zero (hdiag _), ← WithZero.exp_sum] at hv
  rwa [WithZero.exp_inj, sum_neg_distrib, neg_inj] at hv

end Padic

end Matrix
