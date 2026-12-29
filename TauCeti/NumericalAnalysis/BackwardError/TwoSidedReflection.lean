/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.OrthogonalSimilarity
public import TauCeti.NumericalAnalysis.BackwardError.RankOneUpdate

/-!
# Backward error of a computed two-sided reflection

When computing `P B P`, the left multiplication perturbs the input to the right
multiplication. A relative error bound `K` for each pass therefore gives the combined
bound `2 K + K²` in Frobenius norm. This remains true if the algorithm clears entries
known to vanish in the **final** exact product.

`TauCeti.IsComputedTwoSidedReflection.exists_eq` applies the unitary estimate
`TauCeti.exists_eq_conj_of_two_sided_step` to two passes of rank-one updates with a
perturbed Householder vector. The zero-replacement test uses
`unitaryGroupOf.reflection`, which equals `I - v vᵀ` when `vᵀ v = 2`.
`TauCeti.IsComputedTwoSidedReflection.norm_sub_le` gives the corresponding forward bound.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM,
  1996, Lemma 18.3, p. 367.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {rnd : ℝ → ℝ} {u η : ℝ} {n : ℕ} {v : Fin n → ℝ} {B B' : Matrix (Fin n) (Fin n) ℝ}

/-- Both passes use the same computed vector `v'`, with entrywise relative error at most
`η`. The first pass updates the columns of `B`, the second the rows of the intermediate
matrix `C`. An output entry may be set to zero if it vanishes in `P B P`, where `P` is
`unitaryGroupOf.reflection isHermitian_one v`. The normalization `vᵀ v = 2` giving
`P = I - v vᵀ` is assumed only in the error bounds. -/
def IsComputedTwoSidedReflection (rnd : ℝ → ℝ) (u η : ℝ) {n : ℕ} (v : Fin n → ℝ)
    (B B' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  let P := ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ)
  ∃ (v' : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ), (∀ i, |v' i - v i| ≤ η * |v i|) ∧
    (∀ j, IsComputedRankOneUpdate rnd u v' v' (B.col j) (C.col j)) ∧
    ∀ i, ∃ y, IsComputedRankOneUpdate rnd u v' v' (C.row i) y ∧
      ∀ j, B' i j = y j ∨ (B' i j = 0 ∧ (P * B * P) i j = 0)

/-- Unfolding `IsComputedTwoSidedReflection`. -/
theorem isComputedTwoSidedReflection_iff :
    IsComputedTwoSidedReflection rnd u η v B B' ↔
      let P := ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)
      ∃ (v' : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ), (∀ i, |v' i - v i| ≤ η * |v i|) ∧
        (∀ j, IsComputedRankOneUpdate rnd u v' v' (B.col j) (C.col j)) ∧
        ∀ i, ∃ y, IsComputedRankOneUpdate rnd u v' v' (C.row i) y ∧
          ∀ j, B' i j = y j ∨ (B' i j = 0 ∧ (P * B * P) i j = 0) := Iff.rfl

/-- **Backward error of a computed two-sided reflection.** For `vᵀ v = 2` the exact
reflector is `P = I - v vᵀ`. With `K` the single-pass bound using `γ_(n+2)`, the result
is `P (B + E) P` with relative Frobenius error at most `2 K + K²`. -/
theorem IsComputedTwoSidedReflection.exists_eq (h : IsComputedTwoSidedReflection rnd u η v B B')
    (hv : v ⬝ᵥ v = 2) (hn : ((n + 2 : ℕ) : ℝ) * u < 1) :
    let P := ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)
    let K := 2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (n + 2)
    ∃ E : Matrix (Fin n) (Fin n) ℝ, B' = P * (B + E) * P ∧ ‖E‖ ≤ (2 * K + K ^ 2) * ‖B‖ := by
  intro P K
  obtain ⟨v', C, hv', hc, hr⟩ := isComputedTwoSidedReflection_iff.mp h
  choose y hy hz using hr
  let D := Matrix.of y
  have hC : ‖C - P * B‖ ≤ K * ‖B‖ :=
    frobenius_norm_le_of_forall_norm_col_le fun j ↦ by
      simpa only [Matrix.col_sub, Pi.sub_apply, Matrix.col_mul_eq_mulVec_col, P] using
        (hc j).norm_sub_reflection_mulVec_le hv hv' hn
  have hD : ‖Dᵀ - P * Cᵀ‖ ≤ K * ‖Cᵀ‖ :=
    frobenius_norm_le_of_forall_norm_col_le fun i ↦ by
      simpa only [Matrix.col_sub, Pi.sub_apply, Matrix.col_mul_eq_mulVec_col,
        Matrix.col_transpose, D, Matrix.row_of, P] using
        (hy i).norm_sub_reflection_mulVec_le hv hv' hn
  have hD' : ‖D - C * Pᴴ‖ ≤ K * ‖C‖ := by
    rw [← frobenius_norm_transpose (D - C * Pᴴ), transpose_sub, transpose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    simpa only [frobenius_norm_transpose] using hD
  have hP : Pᴴ = P := unitaryGroupOf.conjTranspose_val_reflection_one v
  have hB' : ‖B' - P * B * Pᴴ‖ ≤ ‖D - P * B * Pᴴ‖ := by
    rw [hP]
    apply frobenius_norm_le_of_norm_le
    intro i j
    simp only [Matrix.sub_apply, D, Matrix.of_apply, P]
    rcases hz i j with he | ⟨he, hzero⟩
    · rw [he]
    · rw [he, hzero, sub_zero, norm_zero]
      exact norm_nonneg _
  have hstep := exists_eq_conj_of_two_sided_step (P := P)
    (unitaryGroupOf.val_reflection_one_mem_unitary v) hC hD' hB'
  simpa only [hP] using hstep

/-- **Forward error of a computed two-sided reflection.** For `vᵀ v = 2` and `(n + 2) u < 1`,
the computed `B'` satisfies `‖B' - P B P‖ ≤ (2 K + K²) ‖B‖` in the Frobenius norm, where
`P = I - v vᵀ` and `K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(n+2)`. -/
theorem IsComputedTwoSidedReflection.norm_sub_le (h : IsComputedTwoSidedReflection rnd u η v B B')
    (hv : v ⬝ᵥ v = 2) (hn : ((n + 2 : ℕ) : ℝ) * u < 1) :
    let P := ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)
    let K := 2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (n + 2)
    ‖B' - P * B * P‖ ≤ (2 * K + K ^ 2) * ‖B‖ := by
  intro P K
  obtain ⟨E, hE, hbound⟩ := h.exists_eq hv hn
  have hnorm := frobenius_norm_conj_unitary P E (unitaryGroupOf.val_reflection_one_mem_unitary v)
  have hP : Pᴴ = P := unitaryGroupOf.conjTranspose_val_reflection_one v
  rw [hP] at hnorm
  rw [hE, Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left, hnorm]
  exact hbound

end TauCeti
