/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Matrix.PathWeight
import Mathlib.Tactic.Ring

/-!
# Detailed balance of matrices

Weighted detailed balance identifies the off-diagonal entries after switching the two
indices and their weights. The corresponding diagonal matrix intertwines the matrix
and its transpose, and the matrix is self-adjoint for the pairing weighted by them. When the rows
sum to zero, the weights form a stationary row vector. Detailed balance for given weights is
preserved by sums, differences, scalar multiples, powers and the matrix inverse, and every diagonal
matrix has it. Multiplied along a word, the detailed balance equations relate the path weights of
the word for the matrix and for its transpose; along a closed walk the two path weights agree as
soon as the weight at the start can be cancelled.
-/

public section

open Finset
open scoped Matrix

namespace Matrix

variable {n R : Type*}

/-- A weight satisfies detailed balance when each weighted matrix entry equals
the corresponding weighted transposed entry. -/
def HasDetailedBalance [Mul R] (Q : Matrix n n R) (π : n → R) : Prop :=
  ∀ i j, π i * Q i j = π j * Q j i

/-- The entrywise equations defining detailed balance. -/
theorem hasDetailedBalance_iff [Mul R] {Q : Matrix n n R} {π : n → R} :
    Q.HasDetailedBalance π ↔ ∀ i j, π i * Q i j = π j * Q j i :=
  Iff.rfl

/-- Scaling a matrix preserves its detailed-balance weights. -/
theorem HasDetailedBalance.smul {S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) (t : S) :
    (t • Q).HasDetailedBalance π := by
  rw [hasDetailedBalance_iff]
  intro i j
  simp only [Matrix.smul_apply]
  rw [mul_smul_comm, mul_smul_comm, hasDetailedBalance_iff.mp h i j]

/-- Every diagonal matrix satisfies detailed balance for every weight: the off-diagonal entries
vanish and the diagonal entries do not enter the detailed-balance equations. -/
@[simp]
theorem hasDetailedBalance_diagonal [DecidableEq n] [MulZeroClass R] (d π : n → R) :
    (diagonal d).HasDetailedBalance π := by
  rw [hasDetailedBalance_iff]
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm]

/-- The identity matrix satisfies detailed balance for every weight. -/
@[simp]
theorem hasDetailedBalance_one [DecidableEq n] [MulZeroOneClass R] (π : n → R) :
    (1 : Matrix n n R).HasDetailedBalance π :=
  hasDetailedBalance_diagonal 1 π

/-- The sum of two matrices with the same detailed-balance weights has these weights. -/
theorem HasDetailedBalance.add [NonUnitalNonAssocSemiring R] {P Q : Matrix n n R} {π : n → R}
    (hP : P.HasDetailedBalance π) (hQ : Q.HasDetailedBalance π) :
    (P + Q).HasDetailedBalance π :=
  hasDetailedBalance_iff.mpr fun i j => by
    rw [Matrix.add_apply, Matrix.add_apply, mul_add, mul_add, hasDetailedBalance_iff.mp hP i j,
      hasDetailedBalance_iff.mp hQ i j]

/-- The difference of two matrices with the same detailed-balance weights has these weights. -/
theorem HasDetailedBalance.sub [NonUnitalNonAssocRing R] {P Q : Matrix n n R} {π : n → R}
    (hP : P.HasDetailedBalance π) (hQ : Q.HasDetailedBalance π) :
    (P - Q).HasDetailedBalance π :=
  hasDetailedBalance_iff.mpr fun i j => by
    rw [Matrix.sub_apply, Matrix.sub_apply, mul_sub, mul_sub, hasDetailedBalance_iff.mp hP i j,
      hasDetailedBalance_iff.mp hQ i j]

/-- Subtracting the identity preserves the detailed-balance weights: the diagonal entries do not
enter the detailed-balance equations. -/
theorem HasDetailedBalance.sub_one [DecidableEq n] [NonAssocRing R] {Q : Matrix n n R}
    {π : n → R} (h : Q.HasDetailedBalance π) : (Q - 1).HasDetailedBalance π :=
  h.sub (hasDetailedBalance_one π)

/-- Detailed balance says that the diagonal matrix of the weights intertwines the
matrix and its transpose. The weights may vanish. -/
theorem hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocCommSemiring R] {Q : Matrix n n R} {π : n → R} :
    Q.HasDetailedBalance π ↔ diagonal π * Q = Qᵀ * diagonal π := by
  rw [hasDetailedBalance_iff]
  constructor
  · intro h
    ext i j
    rw [diagonal_mul, mul_diagonal, transpose_apply]
    exact (h i j).trans (mul_comm _ _)
  · intro h i j
    have hij := congrArg (fun M : Matrix n n R ↦ M i j) h
    rw [diagonal_mul, mul_diagonal, transpose_apply] at hij
    exact hij.trans (mul_comm _ _)

/-- Detailed balance is equivalent to symmetry of the matrix weighted on the left.
The entries need no commutativity assumption. -/
theorem hasDetailedBalance_iff_isSymm_diagonal_mul [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring R] {Q : Matrix n n R} {π : n → R} :
    Q.HasDetailedBalance π ↔ (diagonal π * Q).IsSymm := by
  simp only [hasDetailedBalance_iff, IsSymm.ext_iff, diagonal_mul]
  exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Natural powers preserve the detailed-balance weights. -/
theorem HasDetailedBalance.pow [Fintype n] [DecidableEq n] [CommSemiring R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) (k : ℕ) :
    (Q ^ k).HasDetailedBalance π := by
  rw [hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul, transpose_pow]
  exact SemiconjBy.pow_right (hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul.mp h) k

/-- The inverse of a matrix with detailed balance for the weights `π` has detailed balance for
`π`. The matrix need not be invertible, since Mathlib's inverse of a singular matrix is `0`, and the
weights may vanish. -/
theorem HasDetailedBalance.inv [Fintype n] [DecidableEq n] [CommRing R] {Q : Matrix n n R}
    {π : n → R} (h : Q.HasDetailedBalance π) : Q⁻¹.HasDetailedBalance π := by
  rw [hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul] at h ⊢
  by_cases hQ : IsUnit Q.det
  · have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
    rw [transpose_nonsing_inv]
    calc diagonal π * Q⁻¹ = Qᵀ⁻¹ * (Qᵀ * diagonal π) * Q⁻¹ := by
          rw [nonsing_inv_mul_cancel_left _ _ hQt]
      _ = Qᵀ⁻¹ * diagonal π := by
          rw [← h, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hQ]
  · rw [nonsing_inv_apply_not_isUnit _ hQ, Matrix.mul_zero, transpose_zero, Matrix.zero_mul]

/-- When the row sums vanish, detailed-balance weights form a stationary row vector. -/
theorem HasDetailedBalance.vecMul_eq_zero_of_mulVec_one_eq_zero [Fintype n] [NonAssocSemiring R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) (hQ : Q *ᵥ 1 = 0) :
    π ᵥ* Q = 0 := by
  ext j
  have hsum : ∑ i, Q j i = 0 := by
    simpa only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] using congrFun hQ j
  simp only [vecMul, dotProduct, Pi.zero_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ (hasDetailedBalance_iff.mp h i j), ← mul_sum, hsum, mul_zero]

/-- A matrix with detailed balance for the weights `π` is self-adjoint for the weighted pairing
`⟨f, g⟩_π = Σ_i f i * g i * π i`, that is, `⟨Q f, g⟩_π = ⟨f, Q g⟩_π`. -/
theorem HasDetailedBalance.sum_mulVec_mul_mul [Fintype n] [CommSemiring R] {Q : Matrix n n R}
    {π : n → R} (h : Q.HasDetailedBalance π) (f g : n → R) :
    ∑ i, (Q *ᵥ f) i * g i * π i = ∑ i, f i * (Q *ᵥ g) i * π i := by
  simp only [mulVec, dotProduct, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  calc Q i j * f j * g i * π i = π i * Q i j * (f j * g i) := by ring
    _ = π j * Q j i * (f j * g i) := by rw [hasDetailedBalance_iff.mp h i j]
    _ = f j * (Q j i * g i) * π j := by ring

/-- **Detailed balance along a walk.** If `π` satisfies detailed balance for `Q`, then for any
word `w` the weight of its first letter times the path weight of `w` for `Q` equals the weight of
its last letter times the path weight of `w` for `Qᵀ`. -/
theorem HasDetailedBalance.mul_pathWeight_eq [CommMonoid R] {Q : Matrix n n R} {π : n → R}
    (h : Q.HasDetailedBalance π) {k : ℕ} (w : Fin (k + 1) → n) :
    π (w 0) * Q.pathWeight w = π (w (Fin.last k)) * Qᵀ.pathWeight w := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases w using Fin.snocCases with
    | snoc w j =>
      rw [pathWeight_snoc, pathWeight_snoc, Fin.snoc_apply_zero, Fin.snoc_last, transpose_apply,
        ← mul_assoc, ih, mul_right_comm, hasDetailedBalance_iff.1 h, mul_right_comm, mul_assoc]

/-- **Detailed balance gives equal path weights along a closed walk.** If `π` satisfies detailed
balance for `Q` and is nonzero at the start of a closed walk `w`, then the product of the entries
of `Q` along `w` equals the product of the entries along the reversed walk. -/
theorem HasDetailedBalance.pathWeight_eq_of_closed_walk [CommMonoid R] [Zero R]
    [IsLeftCancelMulZero R] {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) {k : ℕ}
    {w : Fin (k + 1) → n} (hw : w (Fin.last k) = w 0) (hπ : π (w 0) ≠ 0) :
    Q.pathWeight w = Qᵀ.pathWeight w :=
  mul_left_cancel₀ hπ (by rw [h.mul_pathWeight_eq, hw])

end Matrix
