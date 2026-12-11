/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Metzler

/-!
# Reversal of rate matrices

For a rate matrix `Q` and positive masses `p`, `Q.reversedRate p` has off-diagonal entry
`p j * Q j i / p i` at `(i, j)`. Its diagonal is chosen to make every row sum zero.
This construction reverses the instantaneous probability flux between distinct states.
Consequently `p ᵥ* Q.reversedRate p = -(p ᵥ* Q)`: it reverses the velocity of the marginal
law, even when that law is not stationary. This identity is the algebraic input for time
reversal of the forward equation.

The diagonal generally differs from that of `Q`. At a stationary positive law it agrees
with the diagonal of `Q`, giving the familiar conjugated transpose.

## References

* A. Campbell et al., *A continuous time framework for discrete denoising models*,
  NeurIPS 2022, arXiv:2205.14987v2, Proposition 1 and Appendix B.1.
-/

public section

open Finset

namespace Matrix

variable {S R : Type*} [Fintype S] [DecidableEq S] [Field R]

/-- The reversed rate matrix at masses `p`: transpose and reweight the off-diagonal rates,
then choose the diagonal so that rows sum to zero. Positive masses are required for its
probabilistic interpretation. -/
def reversedRate (Q : Matrix S S R) (p : S → R) : Matrix S S R :=
  fun i j ↦ if i = j then -∑ k ∈ univ.erase i, p k * Q k i / p i
    else p j * Q j i / p i

/-- The entry formula defining reversal, including its adjusted diagonal. -/
theorem reversedRate_def (Q : Matrix S S R) (p : S → R) :
    Q.reversedRate p = fun i j ↦
      if i = j then -∑ k ∈ univ.erase i, p k * Q k i / p i else p j * Q j i / p i := (rfl)

/-- The reversed diagonal is minus the total reversed rate out of the state. -/
@[simp]
theorem reversedRate_apply_self (Q : Matrix S S R) (p : S → R) (i : S) :
    Q.reversedRate p i i = -∑ k ∈ univ.erase i, p k * Q k i / p i := by
  simp [reversedRate_def]

/-- Off the diagonal, reversal exchanges the source and target and reweights by their masses. -/
@[simp]
theorem reversedRate_apply_of_ne (Q : Matrix S S R) (p : S → R) {i j : S} (hij : i ≠ j) :
    Q.reversedRate p i j = p j * Q j i / p i := by
  simp [reversedRate_def, hij]

/-- The rows of the reversed rate matrix sum to zero, regardless of the original diagonal. -/
@[simp]
theorem sum_reversedRate (Q : Matrix S S R) (p : S → R) (i : S) :
    ∑ j, Q.reversedRate p i j = 0 := by
  rw [← add_sum_erase _ _ (mem_univ i), reversedRate_apply_self]
  have hoff : ∑ j ∈ univ.erase i, Q.reversedRate p i j =
      ∑ j ∈ univ.erase i, p j * Q j i / p i :=
    sum_congr rfl fun _ hj ↦ reversedRate_apply_of_ne Q p (ne_of_mem_erase hj).symm
  rw [hoff, neg_add_cancel]

/-- Multiplying a reversed off-diagonal rate by its source mass recovers the forward flux
in the opposite direction. -/
theorem mul_reversedRate_apply_of_ne (Q : Matrix S S R) {p : S → R} {i j : S}
    (hp : p i ≠ 0) (hij : i ≠ j) :
    p i * Q.reversedRate p i j = p j * Q j i := by
  rw [reversedRate_apply_of_ne Q p hij, mul_div_cancel₀ _ hp]

/-- The diagonal flux of the reversed rate matrix is minus the incoming off-diagonal flux. -/
theorem mul_reversedRate_apply_self (Q : Matrix S S R) {p : S → R} {i : S}
    (hp : p i ≠ 0) :
    p i * Q.reversedRate p i i = -∑ j ∈ univ.erase i, p j * Q j i := by
  rw [reversedRate_apply_self, ← sum_div, mul_neg, mul_div_cancel₀ _ hp]

/-- **Reversal as a conjugated transpose.** With `D` the diagonal matrix of nonzero masses `p`,
`D * Q.reversedRate p = Qᵀ * D - diagonal (p ᵥ* Q)`: off the diagonal the reversed fluxes are the
transposed forward fluxes, and the diagonal is corrected by the velocity `p ᵥ* Q`. No row sums
of `Q` are needed. -/
theorem diagonal_mul_reversedRate (Q : Matrix S S R) {p : S → R} (hp : ∀ i, p i ≠ 0) :
    diagonal p * Q.reversedRate p = Qᵀ * diagonal p - diagonal (p ᵥ* Q) := by
  ext i j
  rw [diagonal_mul, Matrix.sub_apply, mul_diagonal, transpose_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [mul_reversedRate_apply_self Q (hp i), diagonal_apply_eq, vecMul_apply_eq_sum,
      ← add_sum_erase _ _ (mem_univ i)]
    ring
  · rw [mul_reversedRate_apply_of_ne Q (hp i) hij, diagonal_apply_ne _ hij, sub_zero, mul_comm]

/-- Reversing rates reverses the velocity of a row vector. Only the zero row sums of `Q`
and nonzero masses are needed for this algebraic identity. -/
theorem vecMul_reversedRate (Q : Matrix S S R) {p : S → R}
    (hQ : ∀ i, ∑ j, Q i j = 0) (hp : ∀ i, p i ≠ 0) :
    p ᵥ* Q.reversedRate p = -(p ᵥ* Q) := by
  ext i
  rw [vecMul_apply_eq_sum, Pi.neg_apply, vecMul_apply_eq_sum,
    ← add_sum_erase _ _ (mem_univ i), mul_reversedRate_apply_self Q (hp i)]
  have hoff : ∑ j ∈ univ.erase i, p j * Q.reversedRate p j i =
      p i * ∑ j ∈ univ.erase i, Q i j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj ↦
      mul_reversedRate_apply_of_ne Q (hp j) (ne_of_mem_erase hj)
  rw [hoff, ← add_sum_erase univ (fun j ↦ p j * Q j i) (mem_univ i)]
  have hrow := hQ i
  rw [← add_sum_erase _ _ (mem_univ i)] at hrow
  rw [eq_neg_of_add_eq_zero_right hrow, mul_neg]
  abel

/-- Reversing a Metzler matrix at nonnegative masses gives a Q-matrix. For strictly positive
masses these are the reversed jump rates. -/
theorem IsMetzler.isQMatrix_reversedRate [LinearOrder R] [IsStrictOrderedRing R]
    {Q : Matrix S S R} (hQ : Q.IsMetzler) {p : S → R} (hp : ∀ i, 0 ≤ p i) :
    (Q.reversedRate p).IsQMatrix := by
  refine ⟨isMetzler_iff.mpr fun i j hij ↦ ?_, sum_reversedRate Q p⟩
  rw [reversedRate_apply_of_ne Q p hij]
  exact div_nonneg (mul_nonneg (hp j) (hQ.apply_nonneg hij.symm)) (hp i)

/-- At a stationary law with nonzero masses, the reversed diagonal is the original diagonal. -/
theorem reversedRate_apply_self_of_vecMul_eq_zero (Q : Matrix S S R) {p : S → R}
    (hstat : p ᵥ* Q = 0) (i : S) (hp : p i ≠ 0) :
    Q.reversedRate p i i = Q i i := by
  apply mul_left_cancel₀ hp
  rw [mul_reversedRate_apply_self Q hp]
  have h := congrFun hstat i
  rw [vecMul_apply_eq_sum, Pi.zero_apply,
    ← add_sum_erase _ _ (mem_univ i)] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

end Matrix
