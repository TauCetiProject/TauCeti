/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.InnerDistribution
import TauCeti.Data.Matrix.DotProduct

/-!
# Delsarte's inequalities for association schemes

For a subset `Y` with inner distribution `a` and characteristic vector `χ`, the second
eigenmatrix expansion gives `|Y| (aQ)_j = |X| ‖E_j χ‖²`. This yields both Delsarte's
inequalities and their equality criterion (Brouwer and Haemers, *Spectra of Graphs*,
Theorems 11.3.1 and 11.3.2).
-/

public section

open Finset Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- Delsarte's inequalities. If `a` is the inner distribution of `Y` and `Q` is the second
eigenmatrix, then `(aQ)_j` is nonnegative and vanishes exactly when `E j` annihilates the
characteristic vector of `Y`. -/
theorem sum_innerDistribution_mul_dualEigenmatrix_nonneg {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (Y : Finset X) (j : Fin (d + 1)) :
    0 ≤ ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j ∧
      (∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j = 0 ↔
        E j *ᵥ (fun x => if x ∈ Y then 1 else 0) = 0) := by
  obtain rfl | hY := Y.eq_empty_or_nonempty
  · simp [← Pi.zero_def]
  let χ : X → ℝ := fun x ↦ if x ∈ Y then 1 else 0
  have hsymm : (E j).IsSymm := hE.transpose_eq_self h j
  have hproj : (E j *ᵥ χ) ⬝ᵥ (E j *ᵥ χ) = χ ⬝ᵥ (E j *ᵥ χ) := by
    rw [hsymm.dotProduct_mulVec_comm, mulVec_mulVec, (hE.complete.idem j).eq]
  have hsum : (#Y : ℝ) * (∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j) =
      (Fintype.card X : ℝ) * ((E j *ᵥ χ) ⬝ᵥ (E j *ᵥ χ)) := by
    rw [hproj, (adjMat_eq_sum_and_eq_sum_adjMat h hE j).2, smul_mulVec, dotProduct_smul,
      smul_eq_mul, mul_inv_cancel_left₀ h.natCast_card_ne_zero, sum_mulVec, dotProduct_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [χ]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_adjMat_mulVec_indicator,
      mul_comm (dualEigenmatrix rel E i j), mul_assoc]
  have hcard : 0 < (#Y : ℝ) := Nat.cast_pos.mpr hY.card_pos
  constructor
  · rw [← mul_nonneg_iff_of_pos_left hcard, hsum]
    exact mul_nonneg (Nat.cast_nonneg _) (dotProduct_self_nonneg _)
  · rw [← mul_eq_zero_iff_left hcard.ne', hsum, mul_eq_zero_iff_left h.natCast_card_ne_zero,
      dotProduct_self_eq_zero]

end TauCeti
