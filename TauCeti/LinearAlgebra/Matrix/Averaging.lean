/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Centering
public import TauCeti.LinearAlgebra.Projectivization.Projector

/-!
# The averaging matrix

On a type with `n` elements, the averaging matrix `J / n`, with `J` the all-ones matrix, is the
rank-one projector `TauCeti.rankOneProjector 1`. When `n` is invertible in the field, it projects
onto the constant vectors; otherwise it is `0`. It is idempotent; over a field of characteristic
zero, on a nonempty type, it has trace and rank `1`, and its complement `1 - J / n` has rank
`n - 1`. Over `ℝ` this complement is the centering matrix `Matrix.centeringMatrix`. Together with
`J = n (J / n)`, this splits the all-ones matrix, and the adjacency matrices of complete graphs and
their Kronecker products, into complete orthogonal idempotents.

## Main definitions

* `TauCeti.Matrix.averaging`: the averaging matrix `J / n`.

## Main results

* `TauCeti.Matrix.averaging_eq_inv_card_smul_of_one`: the averaging matrix is `n⁻¹ J`.
* `TauCeti.Matrix.isIdempotentElem_averaging`: the averaging matrix is idempotent.
* `TauCeti.Matrix.dotProduct_eq_inv_card_mul_sum_mul_sum_of_dotProduct_mulVec_eq_zero`
  evaluates a pairing when only the averaging term in a decomposition of the identity contributes.
* `TauCeti.Matrix.sum_eq_card_div_card_mul_sum_of_vecMul_eq_zero_or_mulVec_eq_zero`
  specializes this identity to proportional sampling on a finite subset.
* `TauCeti.Matrix.trace_averaging` and `TauCeti.Matrix.rank_averaging`: over a field of
  characteristic zero, on a nonempty type, the averaging matrix has trace and rank `1`.
* `TauCeti.Matrix.rank_one_sub_averaging`: its complement has rank `n - 1`.
* `Matrix.centeringMatrix_eq_one_sub_averaging`: the centering matrix is the complement of the
  real averaging matrix.
* `TauCeti.Matrix.of_one_eq_smul_averaging`: the all-ones matrix is `n` times the averaging
  matrix.
-/

public section

open Matrix

namespace TauCeti.Matrix

variable (K ι : Type*) [Field K] [Fintype ι]

/-- The averaging matrix `J / n` on a type with `n` elements, with `J` the all-ones matrix. When
`n` is invertible in `K` (for instance in characteristic zero), it is the projector onto the
constant vectors; otherwise it is `0`. -/
noncomputable def averaging : Matrix ι ι K :=
  rankOneProjector 1

/-- The averaging matrix is the rank-one projector of the constant vector `1`. -/
theorem averaging_eq_rankOneProjector : averaging K ι = rankOneProjector 1 := by
  rw [averaging]

/-- Every entry of the averaging matrix on a type with `n` elements is `1 / n`. -/
@[simp]
theorem averaging_apply (i j : ι) : averaging K ι i j = (Fintype.card ι : K)⁻¹ := by
  simp [averaging_eq_rankOneProjector, rankOneProjector_apply, one_dotProduct_one]

/-- The averaging matrix on a type with `n` elements is `n⁻¹ J`, with `J` the all-ones matrix. -/
theorem averaging_eq_inv_card_smul_of_one :
    averaging K ι = (Fintype.card ι : K)⁻¹ • of fun _ _ ↦ (1 : K) := by
  ext
  simp

/-- The averaging matrix is idempotent. -/
theorem isIdempotentElem_averaging : IsIdempotentElem (averaging K ι) :=
  isIdempotentElem_rankOneProjector 1

/-- The centering matrix `1 - J / n` is the complement of the real averaging matrix. -/
theorem _root_.Matrix.centeringMatrix_eq_one_sub_averaging [DecidableEq ι] :
    centeringMatrix ι = 1 - averaging ℝ ι := by
  ext i j
  simp [centeringMatrix_apply, Matrix.one_apply]

section Sampling

open Finset

/-- If only the averaging term in a decomposition of the identity contributes to the pairing of
two vectors, their dot product is the product of their sums divided by the number of entries. -/
theorem dotProduct_eq_inv_card_mul_sum_mul_sum_of_dotProduct_mulVec_eq_zero
    {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    [Fintype ι] {E : ι → Matrix X X K} {i₀ : ι} (hsum : ∑ i, E i = 1)
    (havg : E i₀ = averaging K X) {f g : X → K}
    (h : ∀ i ≠ i₀, f ⬝ᵥ (E i *ᵥ g) = 0) :
    f ⬝ᵥ g = (Fintype.card X : K)⁻¹ * (∑ x, f x) * ∑ x, g x := by
  classical
  calc
    _ = f ⬝ᵥ ((∑ i, E i) *ᵥ g) := by rw [hsum, one_mulVec]
    _ = f ⬝ᵥ (E i₀ *ᵥ g) := by
      rw [sum_mulVec, dotProduct_sum, sum_eq_single i₀]
      · exact fun i _ hi ↦ h i hi
      · simp
    _ = _ := by
      rw [havg, averaging_eq_inv_card_smul_of_one, smul_mulVec, of_const_mulVec,
        dotProduct_smul]
      simp only [dotProduct, smul_eq_mul, one_mul, ← sum_mul, mul_assoc]

/-- A subset samples the sum of a function in proportion to its size if the averaging matrix
is the only term of a decomposition of the identity that can contribute to their pairing.
Using the indicator as a row vector avoids requiring the matrices to be symmetric.

In a cometric association scheme, take a Delsarte `2e`-design `Y` and `g = f²` for a function
of degree at most `e`. The design condition kills the indicator in degrees from `1` to `2e`,
and the degree bound on the square kills the remaining components. -/
theorem sum_eq_card_div_card_mul_sum_of_vecMul_eq_zero_or_mulVec_eq_zero
    {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    [Fintype ι] {E : ι → Matrix X X K} {i₀ : ι} (hsum : ∑ i, E i = 1)
    (havg : E i₀ = averaging K X) {Y : Finset X} {g : X → K}
    (h : ∀ i ≠ i₀, (Y : Set X).indicator 1 ᵥ* E i = 0 ∨ E i *ᵥ g = 0) :
    ∑ x ∈ Y, g x = (#Y : K) / Fintype.card X * ∑ x, g x := by
  classical
  have hpair : ∀ i ≠ i₀, (Y : Set X).indicator 1 ⬝ᵥ (E i *ᵥ g) = 0 := by
    intro i hi
    rcases h i hi with hrow | hcol
    · rw [dotProduct_mulVec, hrow, zero_dotProduct]
    · rw [hcol, dotProduct_zero]
  rw [← indicator_one_dotProduct,
    dotProduct_eq_inv_card_mul_sum_mul_sum_of_dotProduct_mulVec_eq_zero hsum havg hpair,
    ← dotProduct_one, indicator_one_dotProduct_one, div_eq_mul_inv, mul_comm (#Y : K)]

end Sampling

variable [CharZero K]

/-- The all-ones matrix is `n` times the averaging matrix. -/
theorem of_one_eq_smul_averaging :
    (of fun _ _ ↦ (1 : K) : Matrix ι ι K) = (Fintype.card ι : K) • averaging K ι := by
  ext i
  have : Nonempty ι := ⟨i⟩
  simp

section Nonempty

variable [Nonempty ι]

private theorem one_dotProduct_one_ne_zero : (1 : ι → K) ⬝ᵥ 1 ≠ 0 := by
  rw [one_dotProduct_one]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- On a nonempty type, the averaging matrix has trace `1`. -/
@[simp]
theorem trace_averaging : (averaging K ι).trace = 1 :=
  trace_rankOneProjector (one_dotProduct_one_ne_zero K ι)

/-- On a nonempty type, the averaging matrix has rank `1`. -/
@[simp]
theorem rank_averaging : (averaging K ι).rank = 1 :=
  rank_rankOneProjector (one_dotProduct_one_ne_zero K ι)

end Nonempty

/-- On a type with `n` elements, the complement `1 - J / n` of the averaging matrix has rank
`n - 1`. -/
@[simp]
theorem rank_one_sub_averaging [DecidableEq ι] :
    (1 - averaging K ι).rank = Fintype.card ι - 1 := by
  cases isEmpty_or_nonempty ι
  · simp [Subsingleton.elim (1 - averaging K ι) 0]
  exact (isIdempotentElem_averaging K ι).one_sub.rank_eq_of_trace_eq <| by
    rw [trace_sub, trace_one, trace_averaging, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end TauCeti.Matrix
