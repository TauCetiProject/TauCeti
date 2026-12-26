/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
import TauCeti.Analysis.Matrix.Normed

/-!
# Bounds on the eigenmatrices of an association scheme

In each column of either eigenmatrix the first entry bounds the absolute values of
all entries. For the first eigenmatrix this controls the eigenvalues of each class
matrix by its valency. Dividing the dual bound by the number of points shows that
each primitive idempotent has entries bounded in absolute value by its common diagonal entry.

See A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Theorem 11.2.1 (iv), p. 167.
-/

public section

open scoped Matrix.Norms.Operator

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
  {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

/-- The absolute value of each entry of the first eigenmatrix is at most the
valency of its column. -/
theorem abs_eigenmatrix_le (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) : |eigenmatrix rel E i j| ≤ valency rel j := by
  obtain ⟨x⟩ := h.nonempty
  have hv : 0 ≤ valency rel j := by
    rw [h.valency_eq_card j x]
    exact Nat.cast_nonneg _
  have hA : ‖adjMat rel j‖ ≤ valency rel j := by
    refine Matrix.linfty_opNorm_le_of_sum_norm_le hv fun y ↦ ?_
    rw [← h.sum_adjMat_apply_eq_valency j y]
    simp [adjMat_apply, apply_ite norm]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (hE.ne_zero i))
  rw [← Real.norm_eq_abs, ← norm_smul, ← adjMat_mul_eq_eigenmatrix_smul h hE]
  exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- The absolute value of each entry of the dual eigenmatrix is at most the
multiplicity of its column. -/
theorem abs_dualEigenmatrix_le (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) : |dualEigenmatrix rel E i j| ≤ (E j).trace := by
  have hP := abs_eigenmatrix_le h hE j i
  have hv := (abs_nonneg _).trans hP
  have hm := (hE.posSemidef h j).trace_nonneg
  have hPQ := congrArg abs (trace_mul_eigenmatrix_apply h hE j i)
  simp only [abs_mul, abs_of_nonneg hm, abs_of_nonneg hv] at hPQ
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hv (h.valency_ne_zero i).symm)
  rw [← hPQ, mul_comm (valency rel i)]
  exact mul_le_mul_of_nonneg_left hP hm

end TauCeti
