/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Coefficients through a block of determinant one

Let `M` be a matrix over `𝕜 = ℝ` or `ℂ` of operator norm at most `L` for the Euclidean norms, let
the columns of `V` have norm at most `R`, and suppose that some rows `e` of `M V` form a square
matrix `F` of determinant `1`. Then the coefficients of a combination `V x` of the columns of `V`
are bounded by its length: `F` carries `x` to the coordinates `e` of `M V x`, so its entries and
those of `F x` are bounded, and Cramer's rule `x = cramer F (F x)` bounds `x`
(`Matrix.abv_cramer_apply_le`).

## Main results

* `Matrix.norm_apply_le_of_det_submatrix_mul_eq_one`: every coefficient of `x` has norm at most
  `k! (L R) ^ (k - 1) L ‖V x‖`, where `k` is the number of columns of `V`.

## References

Adapted from `New.Filling.norm_coeff_le_norm_sum_frameVector` and `New.Filling.norm_adjugate_le`
in `src/New/Spanning/RemainingTerms/FrameCount.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean, where
`M V` is the frame block of an element of the Bessel subgroup.
-/

public section

open WithLp

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
  [DecidableEq ι]

/-- **Coefficients through a block of determinant one.** Let `M` have operator norm at most `L`,
let the columns of `V` have norm at most `R`, and let the rows `e` of `M V` form a matrix of
determinant `1`. Then every coefficient of `x` has norm at most `k! (L R) ^ (k - 1) L ‖V x‖`,
where `k` is the number of columns of `V`. -/
theorem norm_apply_le_of_det_submatrix_mul_eq_one {M : Matrix m n 𝕜} {V : Matrix n ι 𝕜}
    {e : ι → m} {L R : ℝ} (hL : ∀ w : n → 𝕜, ‖toLp 2 (M *ᵥ w)‖ ≤ L * ‖toLp 2 w‖)
    (hR : ∀ l, ‖toLp 2 (V.col l)‖ ≤ R) (hdet : ((M * V).submatrix e id).det = 1)
    (x : ι → 𝕜) (a : ι) :
    ‖x a‖ ≤ (Fintype.card ι).factorial *
      ((L * R) ^ (Fintype.card ι - 1) * (L * ‖toLp 2 (V *ᵥ x)‖)) := by
  set F := (M * V).submatrix e id
  have h_image (x : ι → 𝕜) (i : ι) : ‖(F *ᵥ x) i‖ ≤ L * ‖toLp 2 (V *ᵥ x)‖ := by
    -- Both sides of `hFx` are the dot product of the row `e i` of `M * V` with `x`.
    have hFx : (F *ᵥ x) i = ((M * V) *ᵥ x) (e i) := rfl
    have h := (PiLp.norm_apply_le (toLp 2 (M *ᵥ (V *ᵥ x))) (e i)).trans (hL (V *ᵥ x))
    rwa [PiLp.toLp_apply, mulVec_mulVec, ← hFx] at h
  have h_col (i k : ι) : ‖F i k‖ ≤ L * ‖toLp 2 (V.col k)‖ := by
    have h := h_image (Pi.single k 1) i
    rwa [mulVec_single_one, mulVec_single_one, col_apply] at h
  have hL0 : 0 ≤ L := by
    -- `F` has determinant `1` and `ι` is nonempty, so some entry of `F` is nonzero.
    have : Nonempty ι := ⟨a⟩
    obtain ⟨i, k, hik⟩ : ∃ i k, F i k ≠ 0 := by
      by_contra! h
      rw [show F = 0 from Matrix.ext h, det_zero] at hdet
      exact zero_ne_one hdet
    by_contra! hL
    exact (norm_pos_iff.2 hik).not_ge
      ((h_col i k).trans (mul_nonpos_of_nonpos_of_nonneg hL.le (norm_nonneg _)))
  have h_entry (i k : ι) : ‖F i k‖ ≤ L * R :=
    (h_col i k).trans (mul_le_mul_of_nonneg_left (hR k) hL0)
  -- Cramer's rule: as `det F = 1`, `x` is the solution `cramer F (F x)` of `F x' = F x`.
  have h_cramer : cramer F (F *ᵥ x) = x := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, hdet, one_smul, one_mulVec]
  conv_lhs => rw [← h_cramer]
  simpa only [NormedField.toAbsoluteValue_apply] using
    abv_cramer_apply_le (abv := NormedField.toAbsoluteValue 𝕜) h_entry (h_image x) a

end Matrix
