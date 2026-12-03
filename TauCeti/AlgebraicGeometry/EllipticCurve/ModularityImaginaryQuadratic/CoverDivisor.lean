/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-!
# Degree and Abel sum of the formal cover divisor

Using `WeilDivisor.pointDifference`, this file defines `WeilDivisor.coverDivisor`.
It computes the degree via `WeilDivisor.degree` and the Abel sum via
`Finsupp.linearCombination`, before any geometric principality argument.
-/

public section

namespace TauCeti.AlgebraicGeometry.WeilDivisor

variable {G : Type*}

/-- The formal cover divisor `(S) - (-S) - n(R) + n(-R)` on a type of points with negation. -/
noncomputable def coverDivisor [Neg G] (n : ℤ) (R S : G) : WeilDivisor G :=
  pointDifference S (-S) - n • pointDifference R (-R)

/-- The cover divisor as a difference of point differences. -/
@[simp]
theorem coverDivisor_def [Neg G] (n : ℤ) (R S : G) :
    coverDivisor n R S = pointDifference S (-S) - n • pointDifference R (-R) := by
  simp only [coverDivisor]

/-- The formal cover divisor has unweighted degree zero. -/
theorem coverDivisor_degree [Neg G] (n : ℤ) (R S : G) : degree (coverDivisor n R S) = 0 := by
  rw [coverDivisor_def, degree_sub, map_zsmul]
  simp only [degree_pointDifference, smul_zero, sub_zero]

/-- The Abel sum (the sum of points with their integer coefficients) of `coverDivisor n R S`
is `2 • S - 2 • (n • R)`. -/
theorem coverDivisor_sum [AddCommGroup G] (n : ℤ) (R S : G) :
    Finsupp.linearCombination ℤ (id : G → G) (coverDivisor n R S) =
      (2 : ℤ) • S - (2 : ℤ) • (n • R) := by
  have hpoint (P : G) :
      Finsupp.linearCombination ℤ (id : G → G) (pointDifference P (-P)) = (2 : ℤ) • P := by
    simp only [pointDifference, map_sub, linearCombination_ofPoint, sub_neg_eq_add, two_zsmul]
  calc
    Finsupp.linearCombination ℤ (id : G → G) (coverDivisor n R S) =
        (2 : ℤ) • S - n • ((2 : ℤ) • R) := by
      rw [coverDivisor_def, map_sub, map_zsmul]
      simp only [hpoint]
    _ = (2 : ℤ) • S - (2 : ℤ) • (n • R) := by rw [smul_comm n (2 : ℤ)]

/-- The Abel sum of `coverDivisor n R S` vanishes when `n • R = S`. -/
theorem coverDivisor_sum_eq_zero_of_smul_eq [AddCommGroup G] (n : ℤ) (R : G) {S : G}
    (h : n • R = S) :
    Finsupp.linearCombination ℤ (id : G → G) (coverDivisor n R S) = 0 := by
  rw [coverDivisor_sum, h, sub_self]

end TauCeti.AlgebraicGeometry.WeilDivisor
