/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.RankOneUpdate
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Backward error of a computed two-sided Householder reflection

Reductions to Hessenberg or tridiagonal form apply a reflector `P = I - v vᵀ`, `vᵀ v = 2`, from
both sides: `B ↦ P B P`. In practice `P B` is formed column by column by computed rank-one
updates `(I - v' v'ᵀ) bⱼ` with a computed vector `v'`, `|v' - v| ≤ η |v|` entrywise, giving `C`,
and then `C P` row by row by the same updates applied to the rows of `C` (`P` is symmetric).
A computed entry may be replaced by `0` where the exact `P B P` is `0`, as is done for the
entries that the reflector annihilates.

Under the standard model with unit roundoff `u` and `(n + 2) u < 1`, the result `B'` is an exact
two-sided reflection of a nearby matrix: `B' = P (B + E) P` with `‖E‖ ≤ (2 K + K²) ‖B‖` in the
Frobenius norm, where `K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(n+2)` is the constant of one reflector
applied with a computed vector. The left application has Frobenius error at most `K ‖B‖`, the
right one at most `K (1 + K) ‖B‖`, and `P² = I` moves both errors inside.

As in `TauCeti.IsHouseholderQRStage`, the reflector `P` is exact and only the vector `v'` with
which it is applied is computed; its accuracy `η` is a hypothesis.

## Main definitions

* `TauCeti.IsComputedTwoSidedReflection rnd u η v B B'`: `B'` is a computed value of `P B P`,
  `P = I - v vᵀ`.

## Main results

* `TauCeti.IsComputedTwoSidedReflection.norm_sub_le`: the forward error
  `‖B' - P B P‖ ≤ (2 K + K²) ‖B‖`.
* `TauCeti.IsComputedTwoSidedReflection.exists_eq`: the backward error form
  `B' = P (B + E) P`, `‖E‖ ≤ (2 K + K²) ‖B‖`.

## References

* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 3.5, p. 124.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 18.2, pp. 366–367, and Lemma 18.3, p. 367.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {rnd : ℝ → ℝ} {u η : ℝ} {n : ℕ}

/-- `B'` is a computed value of the two-sided reflection `P B P`, `P = I - v vᵀ`, under the
standard model with unit roundoff `u`. For one computed vector `v'` with `|v' - v| ≤ η |v|`, each
column of `C` is a computed rank-one update `(I - v' v'ᵀ) bⱼ` of the same column of `B`, and each
row `i` of `B'` is a computed rank-one update `y` of row `i` of `C`, in which entries may be
replaced by `0` where the corresponding entry of `P B P` is `0`. -/
def IsComputedTwoSidedReflection (rnd : ℝ → ℝ) (u η : ℝ) {n : ℕ} (v : Fin n → ℝ)
    (B B' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (v' : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ), (∀ i, |v' i - v i| ≤ η * |v i|) ∧
    (∀ j, IsComputedRankOneUpdate rnd u v' v' (B.col j) (C.col j)) ∧
    ∀ i, ∃ y, IsComputedRankOneUpdate rnd u v' v' (C.row i) y ∧
      ∀ j, B' i j = y j ∨ (B' i j = 0 ∧
        (((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) * B * ((unitaryGroupOf.reflection isHermitian_one v :
            GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) i j = 0)

/-- Unfolding `IsComputedTwoSidedReflection`. -/
theorem isComputedTwoSidedReflection_iff {v : Fin n → ℝ} {B B' : Matrix (Fin n) (Fin n) ℝ} :
    IsComputedTwoSidedReflection rnd u η v B B' ↔
      ∃ (v' : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ), (∀ i, |v' i - v i| ≤ η * |v i|) ∧
        (∀ j, IsComputedRankOneUpdate rnd u v' v' (B.col j) (C.col j)) ∧
        ∀ i, ∃ y, IsComputedRankOneUpdate rnd u v' v' (C.row i) y ∧
          ∀ j, B' i j = y j ∨ (B' i j = 0 ∧
            (((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) * B * ((unitaryGroupOf.reflection isHermitian_one v :
                GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) i j = 0) := Iff.rfl

namespace IsComputedTwoSidedReflection

variable {v : Fin n → ℝ} {B B' : Matrix (Fin n) (Fin n) ℝ}

/-- **Forward error of a computed two-sided reflection.** Let `P = I - v vᵀ` with `vᵀ v = 2` and
let `(n + 2) u < 1`. Then `‖B' - P B P‖ ≤ (2 K + K²) ‖B‖` in the Frobenius norm, with
`K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(n+2)`. -/
theorem norm_sub_le (h : IsComputedTwoSidedReflection rnd u η v B B') (hv : v ⬝ᵥ v = 2)
    (hn : ((n + 2 : ℕ) : ℝ) * u < 1) :
    let K := 2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (n + 2)
    ‖B' - ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) * B * ((unitaryGroupOf.reflection isHermitian_one v :
        GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)‖ ≤ (2 * K + K ^ 2) * ‖B‖ := by
  intro K
  obtain ⟨v', C, hv', hcol, hrow⟩ := h
  choose y hy hB' using hrow
  set P := ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ)
  have hPu : P ∈ unitaryGroup (Fin n) ℝ := unitaryGroupOf.val_reflection_one_mem_unitary v
  have hPT : Pᵀ = P := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact unitaryGroupOf.conjTranspose_val_reflection_one v
  obtain ⟨j₀, -⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 fun hv0 : v = 0 ↦ by simp [hv0] at hv
  have hK : 0 ≤ K := (hcol j₀).reflectionErrorConstant_nonneg hv hv' hn
  -- The left application, column by column.
  have hL : ‖C - P * B‖ ≤ K * ‖B‖ :=
    frobenius_norm_le_of_forall_norm_col_le fun j ↦ by
      rw [col_sub, Pi.sub_apply, col_mul_eq_mulVec_col]
      exact (hcol j).norm_sub_reflection_mulVec_le hv hv' hn
  -- The right application, row by row: row `i` of `C P` is `P` applied to row `i` of `C`.
  have hR : ‖of y - C * P‖ ≤ K * ‖C‖ := by
    rw [← frobenius_norm_transpose, ← frobenius_norm_transpose C]
    refine frobenius_norm_le_of_forall_norm_col_le fun i ↦ ?_
    rw [col_transpose, col_transpose, row_sub, Pi.sub_apply, row_mul_eq_vecMul_row,
      ← mulVec_transpose, hPT]
    exact (hy i).norm_sub_reflection_mulVec_le hv hv' hn
  have hC : ‖C‖ ≤ (1 + K) * ‖B‖ := by
    have := norm_add_le (P * B) (C - P * B)
    rw [add_sub_cancel, UnitaryGroup.frobenius_norm_mul_left ⟨P, hPu⟩] at this
    linarith
  -- Replacing an entry by `0` where the exact entry is `0` only decreases the error.
  have hB'Y : ‖B' - P * B * P‖ ≤ ‖of y - P * B * P‖ :=
    frobenius_norm_le_of_norm_le fun i j ↦ by
      rcases hB' i j with hij | ⟨hij, hij'⟩
      · rw [Matrix.sub_apply, Matrix.sub_apply, hij, of_apply]
      · rw [Matrix.sub_apply, Matrix.sub_apply, hij, hij', sub_self, norm_zero]
        exact norm_nonneg _
  have hsplit := norm_add_le (of y - C * P) ((C - P * B) * P)
  rw [UnitaryGroup.frobenius_norm_mul_right ⟨P, hPu⟩, Matrix.sub_mul, sub_add_sub_cancel] at hsplit
  refine hB'Y.trans (hsplit.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hC hK, norm_nonneg B]

/-- **Backward error of a computed two-sided reflection.** Let `P = I - v vᵀ` with `vᵀ v = 2` and
let `(n + 2) u < 1`. Then `B' = P (B + E) P` for a matrix `E` with `‖E‖ ≤ (2 K + K²) ‖B‖` in the
Frobenius norm, where `K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(n+2)`. -/
theorem exists_eq (h : IsComputedTwoSidedReflection rnd u η v B B') (hv : v ⬝ᵥ v = 2)
    (hn : ((n + 2 : ℕ) : ℝ) * u < 1) :
    let K := 2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (n + 2)
    ∃ E : Matrix (Fin n) (Fin n) ℝ,
      B' = ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) * (B + E) * ((unitaryGroupOf.reflection isHermitian_one v :
          GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∧ ‖E‖ ≤ (2 * K + K ^ 2) * ‖B‖ := by
  intro K
  set P := ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ)
  have hPu : P ∈ unitaryGroup (Fin n) ℝ := unitaryGroupOf.val_reflection_one_mem_unitary v
  have hPH : Pᴴ = P := unitaryGroupOf.conjTranspose_val_reflection_one v
  have hPP : P * P = 1 := by
    simpa only [hPH, star_eq_conjTranspose] using mem_unitaryGroup_iff'.1 hPu
  have hconj (X : Matrix (Fin n) (Fin n) ℝ) : P * (P * X * P) * P = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, Matrix.one_mul, Matrix.mul_assoc, hPP,
      Matrix.mul_one]
  -- `E = P B' P - B = P (B' - P B P) P` has the same Frobenius norm as `B' - P B P`.
  refine ⟨P * B' * P - B, by rw [add_sub_cancel, hconj], ?_⟩
  have hE : P * B' * P - B = Pᴴ * (B' - P * B * P) * P := by
    rw [hPH, Matrix.mul_sub, Matrix.sub_mul, hconj]
  rw [hE, frobenius_norm_conj_unitary P _ hPu]
  exact h.norm_sub_le hv hn

end IsComputedTwoSidedReflection

end TauCeti
