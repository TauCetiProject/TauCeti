/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.InnerDistribution
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Delsarte's inequalities for association schemes

For a subset `Y` with inner distribution `a` and characteristic vector `χ`, the second
eigenmatrix expansion gives `|Y| (aQ)_j = |X| ‖E_j χ‖²`. This yields both Delsarte's
inequalities and their equality criterion (Brouwer and Haemers, *Spectra of Graphs*,
Theorems 11.3.1 and 11.3.2).

## Main results

* `Finset.card_mul_sum_innerDistribution_mul_dualEigenmatrix`: the identity
  `|Y| (aQ)_j = |X| χᵀ E_j χ`, for any class function and any `E j` in the adjacency span.
* `TauCeti.sum_innerDistribution_mul_dualEigenmatrix_nonneg`: Delsarte's inequalities and their
  equality criterion.
-/

public section

open Finset Matrix TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The transform `aQ` of the inner distribution `a` of a set `Y` by the second eigenmatrix `Q`,
as a quadratic form in the characteristic vector `χ` of `Y`: `|Y| (aQ)_j = |X| χᵀ E_j χ`. -/
theorem Finset.card_mul_sum_innerDistribution_mul_dualEigenmatrix
    {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    (Y : Finset X) (j : Fin (d + 1)) (hEj : E j ∈ bmAlgebra rel) :
    (#Y : ℝ) * ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j =
      Fintype.card X * ((fun x ↦ if x ∈ Y then (1 : ℝ) else 0) ⬝ᵥ
        (E j *ᵥ (fun x ↦ if x ∈ Y then 1 else 0))) := by
  obtain hX | hX := isEmpty_or_nonempty X
  · simp [Y.eq_empty_of_isEmpty]
  conv_rhs => rw [eq_inv_card_smul_sum_dualEigenmatrix_smul_adjMat hEj, Finset.smul_sum]
  simp only [smul_smul, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_adjMat_mulVec_indicator, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  field_simp

namespace TauCeti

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
    rw [hproj]
    exact Y.card_mul_sum_innerDistribution_mul_dualEigenmatrix j (hE.mem_bmAlgebra j)
  have hcard : 0 < (#Y : ℝ) := Nat.cast_pos.mpr hY.card_pos
  constructor
  · rw [← mul_nonneg_iff_of_pos_left hcard, hsum]
    exact mul_nonneg (Nat.cast_nonneg _) (dotProduct_self_nonneg _)
  · rw [← mul_eq_zero_iff_left hcard.ne', hsum, mul_eq_zero_iff_left h.natCast_card_ne_zero,
      dotProduct_self_eq_zero]

open scoped RealInnerProductSpace Matrix.Norms.Frobenius in
/-- A positive semidefinite matrix has nonnegative dual transform of its class sums. -/
theorem sum_inner_adjMat_mul_dualEigenmatrix_nonneg {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    {B : Matrix X X ℝ} (hBpsd : B.PosSemidef) (j : Fin (d + 1)) :
    0 ≤ ∑ i, ⟪adjMat rel i, B⟫ * dualEigenmatrix rel E i j := by
  have hp : 0 ≤ ⟪E j, B⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact (hE.posSemidef h j).sum_sum_mul_nonneg hBpsd
  rw [(adjMat_eq_sum_and_eq_sum_adjMat h hE j).2, real_inner_smul_left, sum_inner] at hp
  simp_rw [real_inner_smul_left, mul_comm (dualEigenmatrix rel E _ j)] at hp
  exact nonneg_of_mul_nonneg_right hp
    (inv_pos.2 ((Nat.cast_nonneg _).lt_of_ne' h.natCast_card_ne_zero))

end TauCeti
