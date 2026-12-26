/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.NumericalAnalysis.BackwardError.RankOneUpdate

/-!
# Backward error of a computed two-sided reflection

When computing `P B P`, the left multiplication perturbs the input to the right
multiplication. A relative error bound `K` for each pass therefore gives the combined
bound `2 K + K²` in Frobenius norm. This remains true if the algorithm clears entries
known to vanish in the **final** exact product.

* `TauCeti.exists_eq_conj_of_two_sided_step` moves both errors back to the input of
  a unitary similarity.
* `TauCeti.IsComputedTwoSidedReflection.exists_eq` applies this to two passes of
  rank-one updates with a perturbed Householder vector.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM,
  1996, Lemma 18.3, p. 367.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

/-- A computed left multiplication followed by a computed right multiplication, each with
relative Frobenius error at most `K`, amounts to a single perturbation before the unitary
similarity. Any postprocessing that decreases the final error is allowed. -/
theorem exists_eq_conj_of_two_sided_step {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P B C D B' : Matrix ι ι 𝕜} {K : ℝ} (hP : P ∈ unitaryGroup ι 𝕜)
    (hC : ‖C - P * B‖ ≤ K * ‖B‖) (hD : ‖D - C * Pᴴ‖ ≤ K * ‖C‖)
    (hB' : ‖B' - P * B * Pᴴ‖ ≤ ‖D - P * B * Pᴴ‖) :
    ∃ E : Matrix ι ι 𝕜, B' = P * (B + E) * Pᴴ ∧ ‖E‖ ≤ (2 * K + K ^ 2) * ‖B‖ := by
  let E := Pᴴ * (B' - P * B * Pᴴ) * P
  have hPP : P * Pᴴ = 1 := hP.2
  refine ⟨E, ?_, ?_⟩
  · have he : P * E * Pᴴ = B' - P * B * Pᴴ := by
      dsimp only [E]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, one_mul, Matrix.mul_assoc, hPP, mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, he, add_sub_cancel]
  have hright : K * ‖C‖ ≤ (K + K ^ 2) * ‖B‖ := by
    rcases le_total 0 K with hK | hK
    · have hc := norm_sub_norm_le C (P * B)
      rw [UnitaryGroup.frobenius_norm_mul_left ⟨P, hP⟩] at hc
      have hle := hc.trans hC
      linarith only [mul_le_mul_of_nonneg_left hle hK]
    · have := (norm_nonneg _).trans hC
      linarith [mul_nonpos_of_nonpos_of_nonneg hK (norm_nonneg C),
        mul_nonneg (sq_nonneg K) (norm_nonneg B)]
  calc
    ‖E‖ = ‖B' - P * B * Pᴴ‖ := frobenius_norm_conj_unitary P _ hP
    _ ≤ ‖D - P * B * Pᴴ‖ := hB'
    _ ≤ ‖D - C * Pᴴ‖ + ‖C * Pᴴ - P * B * Pᴴ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      have hp : Pᴴ ∈ unitaryGroup ι 𝕜 := Unitary.star_mem hP
      rw [← Matrix.sub_mul, UnitaryGroup.frobenius_norm_mul_right ⟨Pᴴ, hp⟩]
      linarith

variable {rnd : ℝ → ℝ} {u η : ℝ} {n : ℕ} {v : Fin n → ℝ} {B B' : Matrix (Fin n) (Fin n) ℝ}

/-- Both passes use the same computed vector `v'`, with entrywise relative error at most
`η`. The first pass updates the columns of `B`, the second the rows of the intermediate
matrix `C`. An output entry may be set to zero if it vanishes in the exact similarity. -/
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
  obtain ⟨v', C, hv', hc, hr⟩ := h
  choose y hy hz using hr
  let D := Matrix.of y
  have hC : ‖C - P * B‖ ≤ K * ‖B‖ :=
    frobenius_norm_le_of_forall_norm_col_le fun j ↦
      (hc j).norm_sub_reflection_mulVec_le hv hv' hn
  have hD : ‖Dᵀ - P * Cᵀ‖ ≤ K * ‖Cᵀ‖ :=
    frobenius_norm_le_of_forall_norm_col_le fun i ↦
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
    change ‖B' i j - (P * B * P) i j‖ ≤ ‖y i j - (P * B * P) i j‖
    rcases hz i j with he | ⟨he, hzero⟩
    · rw [he]
    · change (P * B * P) i j = 0 at hzero
      rw [he, hzero, sub_zero, norm_zero]
      exact norm_nonneg _
  have hstep := exists_eq_conj_of_two_sided_step (P := P)
    (unitaryGroupOf.val_reflection_one_mem_unitary v) hC hD' hB'
  simpa only [hP] using hstep

end TauCeti
