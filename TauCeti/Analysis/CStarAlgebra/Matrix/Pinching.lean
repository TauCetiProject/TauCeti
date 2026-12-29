/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# The pinching inequality for C⋆-matrices

For a C⋆-algebra `A` and a finite index type `n`, this file compares a positive matrix
`M ∈ M_n(A)` with its diagonal part `diag(M₁₁, …, Mₙₙ)`.

* `CStarMatrix.le_card_smul_ofMatrix_diagonal`: the **pinching inequality**
  `M ≤ n • diag(M₁₁, …, Mₙₙ)` for positive `M`. It holds because the quadratic form
  `q(y) = ∑ᵢⱼ yᵢ⋆ Mᵢⱼ yⱼ` of `M` is positive, and summing `q(xₖ eₖ - xₗ eₗ)` over all pairs
  `(k, l)` gives twice the quadratic form of `n • diag(M₁₁, …, Mₙₙ) - M` at `x`.

The factor `n` cannot be lowered: the all-ones matrix in `M_n(ℂ)` is positive with norm `n` and
has diagonal part `1`.
-/

public section

open Matrix

namespace CStarMatrix

variable {n A : Type*} [Fintype n] [DecidableEq n] [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A]

/-- **The pinching inequality.** A positive matrix `M` over a C⋆-algebra is bounded by `n` times
its diagonal part: `M ≤ n • diag(M₁₁, …, Mₙₙ)`. -/
theorem le_card_smul_ofMatrix_diagonal {M : CStarMatrix n n A} (hM : 0 ≤ M) :
    M ≤ (Fintype.card n : ℝ) • ofMatrix (diagonal fun i => M i i) := by
  rw [← sub_nonneg, nonneg_iff_forall_sum_nonneg]
  intro x
  set S := ∑ i, star (x i) * M i i * x i
  set Q := ∑ i, ∑ j, star (x i) * M i j * x j
  -- The quadratic form of `n • diag(M₁₁, …, Mₙₙ) - M` at `x` is `n • S - Q`.
  have hN : ∑ i, ∑ j, star (x i) *
      ((Fintype.card n : ℝ) • ofMatrix (diagonal fun i => M i i) - M) i j * x j =
      (Fintype.card n : ℝ) • S - Q := by
    simp only [sub_apply, smul_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_smul_comm,
      smul_mul_assoc, ← Finset.smul_sum, sum_star_mul_diagonal_mul, S, Q]
  -- Summing the quadratic form of `M` at `xₖ eₖ - xₗ eₗ` over all `(k, l)` gives `2 (n • S - Q)`.
  have hsum : ∑ k, ∑ l, ∑ i, ∑ j,
      star ((Pi.single k (x k) - Pi.single l (x l) : n → A) i) * M i j *
        (Pi.single k (x k) - Pi.single l (x l) : n → A) j =
      ((Fintype.card n : ℝ) • S - Q) + ((Fintype.card n : ℝ) • S - Q) := by
    simp only [sum_star_mul_mul_single_sub_single, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [Finset.sum_comm (f := fun k l => star (x l) * M l k * x k)]
    simp only [← Finset.smul_sum, S, Q]
    abel
  have h0 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => Finset.sum_nonneg
    fun l (_ : l ∈ Finset.univ) => nonneg_iff_forall_sum_nonneg.mp hM
      (Pi.single k (x k) - Pi.single l (x l))
  rw [hsum, ← two_smul ℝ] at h0
  rw [hN]
  exact nonneg_of_smul_nonneg_of_pos_left h0 two_pos

end CStarMatrix
