/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.L1Norm
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic

/-!
# Coefficient length of the generic determinant

The determinant in independent variables, over a seminormed commutative ring in which `1` has
norm one, has coefficient length at most the number of permutations. Together with its total
degree this controls its use in arithmetic estimates for polynomial values.
-/

public section

open MvPolynomial Finset

namespace Matrix

/-- The coefficient length of the generic determinant is at most the number of permutations of
the columns. -/
theorem l1Norm_det_mvPolynomialX_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedCommRing R] [NormOneClass R] :
    (mvPolynomialX ι ι R).det.l1Norm ≤ ((Fintype.card ι).factorial : ℝ) := by
  rw [← submatrix_id_id (mvPolynomialX ι ι R), det_submatrix_mvPolynomialX_eq_sum_monomial]
  refine (l1Norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, (1 : ℝ) := sum_le_sum fun σ _ ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
        simp [hσ, l1Norm_monomial, l1Norm_neg]
    _ = _ := by simp [Fintype.card_perm]

end Matrix
