/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Simultaneous autoregressions are conditional autoregressions

Let `S` be a finite set of sites. A *simultaneous autoregression* is the solution `x` of
`x = μ + B (x - μ) + ε`, where `B` has zero diagonal, `I - B` is nonsingular and the noise `ε` has
independent centred components of variances `v i > 0`. Its covariance matrix is
`(I - B)⁻¹ Λ (I - B)⁻ᵀ` with `Λ = diag(v)`. A *conditional autoregression* prescribes instead the
regression coefficients `C i j` (zero diagonal) and the variances `κ i > 0` of each coordinate given
the others; its covariance matrix is `(I - C)⁻¹ M` with `M = diag(κ)`.

This file proves the matrix identities that make every simultaneous autoregression a conditional
autoregression, for exactly one pair `(C, κ)`. The precision matrix, the inverse of the covariance
matrix, is `M⁻¹ (I - C) = (I - B)ᵀ Λ⁻¹ (I - B)`; its diagonal is `κ⁻¹` and its off-diagonal part is
`-M⁻¹ C`. The coefficient `C i j` can be nonzero only if `i` and `j` are neighbours for `B`, in
one direction or the other, or have a common neighbour `l`, with `B l i` and `B l j` nonzero. The
converse fails, because the three contributions to `C i j` may cancel.

All statements are algebraic, and no probability law occurs. They hold over any field, except that
the last one, which asserts `κ i > 0`, is over a linearly ordered field.

## Main results

* `TauCeti.transpose_one_sub_mul_inv_diagonal_mul_one_sub_apply`: the entries of the precision
  matrix `(I - B)ᵀ Λ⁻¹ (I - B)` of a simultaneous autoregression.
* `TauCeti.exists_car_of_precision`: every matrix without zero diagonal entries is
  `diag(κ)⁻¹ (I - C)` for a `C` with zero diagonal and `κ` the inverses of its diagonal entries.
* `TauCeti.eq_and_eq_of_inv_one_sub_mul_diagonal_eq`: the covariance matrix `(I - C)⁻¹ M` of a
  conditional autoregression determines the coefficients `C` and the conditional variances `κ`.
* `TauCeti.exists_unique_car_of_sar`: every simultaneous autoregression is a conditional
  autoregression, for a unique pair `(C, κ)`.

## References

* J. Besag, *Spatial interaction and the statistical analysis of lattice systems*, Journal of the
  Royal Statistical Society, Series B 36 (1974), 192–236, (4.12)–(4.13), p. 201.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, p. 37.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, CRC Press, 2019,
  Proposition 3.1, pp. 53–54.
-/

public section

open Matrix

namespace TauCeti

variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]

/-- The entries of the precision matrix `(I - B)ᵀ diag(v)⁻¹ (I - B)` of a simultaneous
autoregression with coefficients `B` and nonzero noise variances `v`. The diagonal of `B` is
arbitrary. -/
theorem transpose_one_sub_mul_inv_diagonal_mul_one_sub_apply (B : Matrix S S K) {v : S → K}
    (hv : ∀ i, v i ≠ 0) (i j : S) :
    ((1 - B)ᵀ * (diagonal v)⁻¹ * (1 - B) : Matrix S S K) i j =
      (1 : Matrix S S K) i j / v i - B i j / v i - B j i / v j + ∑ l, B l i * B l j / v l := by
  have hexpand : (1 - B)ᵀ * diagonal v⁻¹ * (1 - B) =
      diagonal v⁻¹ - diagonal v⁻¹ * B - Bᵀ * diagonal v⁻¹ + Bᵀ * diagonal v⁻¹ * B := by
    rw [transpose_sub, transpose_one]
    noncomm_ring
  have hsum : (Bᵀ * diagonal v⁻¹ * B) i j = ∑ l, B l i * B l j / v l := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_diagonal, transpose_apply, Pi.inv_apply]
    ring
  have hone : diagonal v⁻¹ i j = (1 : Matrix S S K) i j / v i := by
    rw [diagonal_apply, Matrix.one_apply, ite_div, one_div, zero_div, Pi.inv_apply]
  rw [inv_diagonal_of_ne_zero hv, hexpand]
  simp only [Matrix.add_apply, Matrix.sub_apply, hsum, hone, diagonal_mul, mul_diagonal,
    transpose_apply, Pi.inv_apply, div_eq_mul_inv, mul_comm (v i)⁻¹]

/-- **A conditional autoregression with a prescribed precision matrix.** Let `P` be a matrix without
zero diagonal entries, and let `κ i = (P i i)⁻¹`. Then there is a matrix `C` with zero diagonal and
`diag(κ)⁻¹ (I - C) = P`, and for it `(I - C)⁻¹ diag(κ) = P⁻¹`. For singular `P` both inverses are
`0` by convention. -/
theorem exists_car_of_precision (P : Matrix S S K) (hP : ∀ i, P i i ≠ 0) :
    ∃ C : Matrix S S K, (∀ i, C i i = 0) ∧
      (1 - C)⁻¹ * diagonal (fun i ↦ (P i i)⁻¹) = P⁻¹ ∧
      (diagonal fun i ↦ (P i i)⁻¹)⁻¹ * (1 - C) = P := by
  have hdet : IsUnit (diagonal fun i ↦ (P i i)⁻¹).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_diagonal.2 <|
      Pi.isUnit_iff.2 fun i ↦ (inv_ne_zero (hP i)).isUnit)
  refine ⟨1 - diagonal (fun i ↦ (P i i)⁻¹) * P, fun i ↦ ?_, ?_, ?_⟩
  · rw [Matrix.sub_apply, one_apply_eq, diagonal_mul, inv_mul_cancel₀ (hP i), sub_self]
  · rw [sub_sub_cancel, Matrix.mul_inv_rev, nonsing_inv_mul_cancel_right _ _ hdet]
  · rw [sub_sub_cancel, nonsing_inv_mul_cancel_left _ _ hdet]

/-- **The covariance matrix determines the conditional autoregression.** Let `C` and `C'` have zero
diagonal, let `I - C` be nonsingular and let `κ` have no zero entry. If
`(I - C)⁻¹ diag(κ) = (I - C')⁻¹ diag(κ')`, then `C = C'` and `κ = κ'`. Nothing is assumed about
`I - C'` or `κ'`. -/
theorem eq_and_eq_of_inv_one_sub_mul_diagonal_eq {C C' : Matrix S S K} {κ κ' : S → K}
    (hC : ∀ i, C i i = 0) (hC' : ∀ i, C' i i = 0) (hdet : (1 - C).det ≠ 0) (hκ : ∀ i, κ i ≠ 0)
    (h : (1 - C)⁻¹ * diagonal κ = (1 - C')⁻¹ * diagonal κ') : C = C' ∧ κ = κ' := by
  have hunit : IsUnit ((1 - C')⁻¹ * diagonal κ').det := by
    rw [← h, det_mul]
    exact (isUnit_nonsing_inv_det _ hdet.isUnit).mul
      ((isUnit_iff_isUnit_det _).1 (isUnit_diagonal.2 <| Pi.isUnit_iff.2 fun i ↦ (hκ i).isUnit))
  rw [det_mul, IsUnit.mul_iff, isUnit_nonsing_inv_det_iff, ← isUnit_iff_isUnit_det (diagonal κ'),
    isUnit_diagonal, Pi.isUnit_iff] at hunit
  have hκ' : ∀ i, κ' i ≠ 0 := fun i ↦ (hunit.2 i).ne_zero
  have hinv := congrArg (·⁻¹) h
  simp only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hdet.isUnit,
    nonsing_inv_nonsing_inv _ hunit.1, inv_diagonal_of_ne_zero hκ,
    inv_diagonal_of_ne_zero hκ'] at hinv
  have hentry (i j : S) : (κ i)⁻¹ * (1 - C) i j = (κ' i)⁻¹ * (1 - C') i j := by
    simpa only [diagonal_mul, Pi.inv_apply] using congrFun₂ hinv i j
  have hκκ' : κ = κ' := funext fun i ↦ by simpa [hC, hC'] using hentry i i
  refine ⟨sub_right_injective (b := (1 : Matrix S S K)) (ext fun i j ↦ ?_), hκκ'⟩
  exact mul_left_cancel₀ (inv_ne_zero (hκ i)) (hκκ' ▸ hentry i j)

/-- **Simultaneous autoregressions are conditional autoregressions.** Let `B` have zero diagonal
with `I - B` nonsingular, and let `v > 0`. The covariance matrix `(I - B)⁻¹ diag(v) (I - B)⁻ᵀ` of
the simultaneous autoregression is the covariance matrix `(I - C)⁻¹ diag(κ)` of a conditional
autoregression with `C` of zero diagonal and `κ > 0`. This pair satisfies
`diag(κ)⁻¹ (I - C) = (I - B)ᵀ diag(v)⁻¹ (I - B)` and `κ i⁻¹ = v i⁻¹ + ∑ j, B j i ^ 2 / v j`, and if
`C i j ≠ 0` with `i ≠ j`, then `B i j ≠ 0`, `B j i ≠ 0`, or `B l i * B l j ≠ 0` for some `l`. It is
the only pair with this covariance matrix and `C` of zero diagonal, among all `κ`, positive or
not. -/
theorem exists_unique_car_of_sar [LinearOrder K] [IsStrictOrderedRing K] {B : Matrix S S K}
    (hB : ∀ i, B i i = 0) (hdet : (1 - B).det ≠ 0) {v : S → K} (hv : ∀ i, 0 < v i) :
    ∃ (C : Matrix S S K) (κ : S → K), (∀ i, C i i = 0) ∧ (∀ i, 0 < κ i) ∧
      (1 - B)⁻¹ * diagonal v * (1 - B)⁻¹ᵀ = (1 - C)⁻¹ * diagonal κ ∧
      (diagonal κ)⁻¹ * (1 - C) = (1 - B)ᵀ * (diagonal v)⁻¹ * (1 - B) ∧
      (∀ i, (κ i)⁻¹ = (v i)⁻¹ + ∑ j, B j i ^ 2 / v j) ∧
      (∀ i j, i ≠ j → C i j ≠ 0 → B i j ≠ 0 ∨ B j i ≠ 0 ∨ ∃ l, B l i * B l j ≠ 0) ∧
      ∀ (C' : Matrix S S K) (κ' : S → K), (∀ i, C' i i = 0) →
        (1 - B)⁻¹ * diagonal v * (1 - B)⁻¹ᵀ = (1 - C')⁻¹ * diagonal κ' → C' = C ∧ κ' = κ := by
  have hv' : ∀ i, v i ≠ 0 := fun i ↦ (hv i).ne'
  have hentry := transpose_one_sub_mul_inv_diagonal_mul_one_sub_apply B hv'
  have hvdet : IsUnit (diagonal v).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_diagonal.2 <| Pi.isUnit_iff.2 fun i ↦ (hv' i).isUnit)
  have hPinv : ((1 - B)ᵀ * (diagonal v)⁻¹ * (1 - B))⁻¹ =
      (1 - B)⁻¹ * diagonal v * (1 - B)⁻¹ᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hvdet,
      ← transpose_nonsing_inv, Matrix.mul_assoc]
  set P := (1 - B)ᵀ * (diagonal v)⁻¹ * (1 - B)
  have hdiag (i : S) : P i i = (v i)⁻¹ + ∑ j, B j i ^ 2 / v j := by
    simp only [hentry, one_apply_eq, hB, zero_div, sub_zero, one_div, sq]
  have hpos (i : S) : 0 < P i i := by
    rw [hdiag]
    exact add_pos_of_pos_of_nonneg (inv_pos.2 (hv i))
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hv j).le)
  have hκ (i : S) : (P i i)⁻¹ ≠ 0 := (inv_pos.2 (hpos i)).ne'
  obtain ⟨C, hC, hcov, hCP⟩ := exists_car_of_precision P fun i ↦ (hpos i).ne'
  rw [hPinv] at hcov
  refine ⟨C, fun i ↦ (P i i)⁻¹, hC, fun i ↦ inv_pos.2 (hpos i), hcov.symm, hCP,
    fun i ↦ (inv_inv _).trans (hdiag i), fun i j hij hCij ↦ ?_, fun C' κ' hC' h ↦ ?_⟩
  · contrapose! hCij
    have hPij : P i j = 0 := by
      simp [hentry, one_apply_ne hij, hCij.1, hCij.2.1, hCij.2.2]
    have h := congrFun₂ hCP i j
    rw [inv_diagonal_of_ne_zero hκ, diagonal_mul, Pi.inv_apply, inv_inv, hPij, Matrix.sub_apply,
      one_apply_ne hij, zero_sub, mul_eq_zero, neg_eq_zero] at h
    exact h.resolve_left (hpos i).ne'
  · have hcovdet : IsUnit ((1 - B)⁻¹ * diagonal v * (1 - B)⁻¹ᵀ).det := by
      rw [det_mul, det_mul, det_transpose]
      exact ((isUnit_nonsing_inv_det _ hdet.isUnit).mul hvdet).mul
        (isUnit_nonsing_inv_det _ hdet.isUnit)
    have hCdet : IsUnit (1 - C).det := by
      rw [← hcov, det_mul, IsUnit.mul_iff, isUnit_nonsing_inv_det_iff] at hcovdet
      exact hcovdet.1
    exact (eq_and_eq_of_inv_one_sub_mul_diagonal_eq hC hC' hCdet.ne_zero hκ
      (hcov.trans h)).imp Eq.symm Eq.symm

end TauCeti
