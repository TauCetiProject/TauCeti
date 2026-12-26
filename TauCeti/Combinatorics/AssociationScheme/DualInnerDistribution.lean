/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.InnerDistribution
import Mathlib.Tactic.FieldSimp

/-!
# The dual inner distribution

The entries of the inner distribution transformed by the second eigenmatrix are scaled
quadratic forms in the characteristic vector (Brouwer–Haemers, *Spectra of Graphs*, §11.3).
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
