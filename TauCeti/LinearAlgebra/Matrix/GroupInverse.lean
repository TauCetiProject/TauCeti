/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The group inverse of a square matrix

A *group inverse* of a square matrix `A` is a matrix `X` with

`A * X * A = A`, `X * A * X = X` and `A * X = X * A`,

Penrose's first two equations together with commutation (a `{1, 2, 5}`-inverse). When it exists,
`A` lies in a subgroup of the multiplicative monoid of matrices, with identity the idempotent
`A * X`, and `X` is the inverse of `A` there. There is at most one group inverse, in any
semigroup (`TauCeti.eq_of_mul_mul_self_of_commute`).

Over a field, this file decides when the group inverse exists. If `A = F * G` is a full-rank
factorization, with `F : Matrix n k K` and `G : Matrix k n K` both of rank `card k`, then `A` has a
group inverse exactly when the `k × k` matrix `G * F` is invertible, and it is then
`F * (G * F)⁻¹ ^ 2 * G` (Cline). Since every matrix has a full-rank factorization, a group inverse
exists exactly when `rank (A ^ 2) = rank A`.

## Main results

* `Matrix.rank_sq_eq_of_mul_mul_eq_self_of_commute`: a matrix with a group inverse has
  `rank (A ^ 2) = rank A`, over a commutative semiring with the strong rank condition.
* `Matrix.mul_mul_mul_inv_sq_mul` and `Matrix.mul_inv_sq_mul_mul_mul`: both products of `F * G`
  with `F * (G * F)⁻¹ ^ 2 * G` equal `F * (G * F)⁻¹ * G`, over a commutative ring.
* `Matrix.groupInverse_mul_inv_sq_mul`: **Cline's formula**, over a commutative ring: if `G * F` is
  invertible, then `F * (G * F)⁻¹ ^ 2 * G` is a group inverse of `F * G`.
* `Matrix.isUnit_mul_iff_rank_sq_eq`: over a field, for `F` and `G` of rank `card k`, the matrix
  `G * F` is invertible exactly when `rank ((F * G) ^ 2) = rank (F * G)`.
* `Matrix.exists_groupInverse_iff_rank_sq_eq`: over a field, `A` has a group inverse exactly when
  `rank (A ^ 2) = rank A`.
* `Matrix.exists_groupInverse_iff_isUnit_mul`: **Cline's criterion**, over a field: for `F` and `G`
  of rank `card k`, the product `F * G` has a group inverse exactly when `G * F` is invertible.

## References

* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, Ch. 4 §4, Theorem 2 p. 156 and Theorem 3 (Cline) p. 157.
* R. E. Cline, *Inverses of rank invariant powers of a matrix*, SIAM J. Numer. Anal. **5** (1968),
  182–197.
-/

public section

namespace Matrix

variable {n k : Type*} [Fintype n]

/-- A square matrix with a group inverse, that is, with some `X` such that `A * X * A = A` and
`A * X = X * A`, satisfies `rank (A ^ 2) = rank A`. The equation `X * A * X = X` is not needed. -/
theorem rank_sq_eq_of_mul_mul_eq_self_of_commute [DecidableEq n] {R : Type*} [CommSemiring R]
    [StrongRankCondition R] {A X : Matrix n n R} (h₁ : A * X * A = A) (h₅ : Commute A X) :
    (A ^ 2).rank = A.rank := by
  refine le_antisymm (by rw [sq]; exact rank_mul_le_left A A) ?_
  -- `A = A * X * A = X * A ^ 2`
  have hA : A = X * A ^ 2 := by rw [sq, ← Matrix.mul_assoc, ← h₅.eq, h₁]
  calc A.rank = (X * A ^ 2).rank := by rw [← hA]
    _ ≤ (A ^ 2).rank := rank_mul_le_right X _

section CommRing

variable {R : Type*} [CommRing R] [Fintype k] [DecidableEq k]

/-- The product of `F * G` with `F * (G * F)⁻¹ ^ 2 * G` on the right is `F * (G * F)⁻¹ * G`.
When `G * F` is singular, both sides vanish, since then `(G * F)⁻¹ = 0`. -/
theorem mul_mul_mul_inv_sq_mul (F : Matrix n k R) (G : Matrix k n R) :
    F * G * (F * (G * F)⁻¹ ^ 2 * G) = F * (G * F)⁻¹ * G := by
  by_cases h : IsUnit (G * F).det
  · simp only [sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G F, mul_nonsing_inv_cancel_left _ _ h]
  · simp [nonsing_inv_apply_not_isUnit _ h]

/-- The product of `F * (G * F)⁻¹ ^ 2 * G` with `F * G` on the right is `F * (G * F)⁻¹ * G`.
When `G * F` is singular, both sides vanish, since then `(G * F)⁻¹ = 0`. -/
theorem mul_inv_sq_mul_mul_mul (F : Matrix n k R) (G : Matrix k n R) :
    F * (G * F)⁻¹ ^ 2 * G * (F * G) = F * (G * F)⁻¹ * G := by
  by_cases h : IsUnit (G * F).det
  · simp only [sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G F, nonsing_inv_mul_cancel_left _ _ h]
  · simp [nonsing_inv_apply_not_isUnit _ h]

/-- **Cline's formula.** Over a commutative ring, if `G * F` is invertible, then
`X = F * (G * F)⁻¹ ^ 2 * G` is a group inverse of `F * G`: it satisfies `(F * G) * X * (F * G) =
F * G`, `X * (F * G) * X = X` and `(F * G) * X = X * (F * G)`. -/
theorem groupInverse_mul_inv_sq_mul {F : Matrix n k R} {G : Matrix k n R} (h : IsUnit (G * F)) :
    F * G * (F * (G * F)⁻¹ ^ 2 * G) * (F * G) = F * G ∧
      F * (G * F)⁻¹ ^ 2 * G * (F * G) * (F * (G * F)⁻¹ ^ 2 * G) = F * (G * F)⁻¹ ^ 2 * G ∧
        F * G * (F * (G * F)⁻¹ ^ 2 * G) = F * (G * F)⁻¹ ^ 2 * G * (F * G) := by
  have h' := (isUnit_iff_isUnit_det _).mp h
  refine ⟨?_, ?_, by rw [mul_mul_mul_inv_sq_mul F G, mul_inv_sq_mul_mul_mul F G]⟩
  · rw [mul_mul_mul_inv_sq_mul F G]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G F, nonsing_inv_mul_cancel_left _ _ h']
  · rw [mul_inv_sq_mul_mul_mul F G]
    simp only [sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G F, mul_nonsing_inv_cancel_left _ _ h']

end CommRing

section Field

variable {K : Type*} [Field K] [Fintype k] [DecidableEq k] {F : Matrix n k K} {G : Matrix k n K}

/-- Over a field, let `F` and `G` both have rank `card k`. Then the `k × k` matrix `G * F` is
invertible exactly when `rank ((F * G) ^ 2) = rank (F * G)`. -/
theorem isUnit_mul_iff_rank_sq_eq [DecidableEq n] (hF : F.rank = Fintype.card k)
    (hG : G.rank = Fintype.card k) : IsUnit (G * F) ↔ ((F * G) ^ 2).rank = (F * G).rank := by
  -- `rank ((F * G) ^ 2) = rank (F * (G * F) * G) = rank (G * F)` and `rank (F * G) = card k`
  rw [sq, show F * G * (F * G) = F * (G * F) * G by simp only [Matrix.mul_assoc],
    rank_mul_eq_left_of_rank_eq_card _ G hG, rank_mul_eq_right_of_rank_eq_card F _ hF,
    rank_mul_eq_right_of_rank_eq_card F G hF, hG, rank_eq_card_iff_det_ne_zero,
    isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- **Existence of the group inverse.** Over a field, a square matrix `A` has a group inverse, a
matrix `X` with `A * X * A = A`, `X * A * X = X` and `A * X = X * A`, exactly when
`rank (A ^ 2) = rank A`. -/
theorem exists_groupInverse_iff_rank_sq_eq [DecidableEq n] (A : Matrix n n K) :
    (∃ X : Matrix n n K, A * X * A = A ∧ X * A * X = X ∧ A * X = X * A) ↔
      (A ^ 2).rank = A.rank := by
  refine ⟨fun ⟨X, h₁, _, h₅⟩ ↦ rank_sq_eq_of_mul_mul_eq_self_of_commute h₁ h₅, fun h ↦ ?_⟩
  -- factor `A = L * R` through `Fin (rank A)`; both factors then have rank `rank A`
  obtain ⟨L, R, hA⟩ := exists_eq_mul_fin_rank A
  have hR : R.rank = Fintype.card (Fin A.rank) := by
    refine le_antisymm R.rank_le_card_height ?_
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin _
      _ = (L * R).rank := congrArg rank hA
      _ ≤ R.rank := rank_mul_le_right L R
  have hL : L.rank = Fintype.card (Fin A.rank) := rank_left_factor_eq (by simp) hA
  rw [hA] at h ⊢
  exact ⟨_, groupInverse_mul_inv_sq_mul ((isUnit_mul_iff_rank_sq_eq hL hR).mpr h)⟩

/-- **Cline's criterion.** Over a field, let `F : Matrix n k K` and `G : Matrix k n K` both have
rank `card k`. Then `F * G` has a group inverse exactly when `G * F` is invertible; the group
inverse is then `F * (G * F)⁻¹ ^ 2 * G` (`Matrix.groupInverse_mul_inv_sq_mul`). -/
theorem exists_groupInverse_iff_isUnit_mul (hF : F.rank = Fintype.card k)
    (hG : G.rank = Fintype.card k) :
    (∃ X : Matrix n n K, F * G * X * (F * G) = F * G ∧ X * (F * G) * X = X ∧
      F * G * X = X * (F * G)) ↔ IsUnit (G * F) := by
  classical
  exact (exists_groupInverse_iff_rank_sq_eq _).trans (isUnit_mul_iff_rank_sq_eq hF hG).symm

end Field

end Matrix
