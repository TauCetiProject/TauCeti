/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Remainder
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Determinant
import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate

/-!
# The determinant of the Taylor matrix: reference values

The graded comparison matrices of the weights `1`, `2` and `3` are `[1]`, `[[1, 1], [2, -2]]` and
`[[2, 2, 2], [3, 0, -3], [0, 3, -3]]`: the remainder matrices of `E_1`, `E_2` and `E_3` with the
row of the divisor `m` of `n` multiplied by `D_{m,n/m}`, where `D_{1,2} = 1`, `D_{2,1} = 2`,
`D_{1,3} = 2` and `D_{3,1} = 3`. They are computed from the existing examples
`TauCeti.Examples.simultaneousRemainderMatrix_one`,
`TauCeti.Examples.simultaneousRemainderMatrix_two` and
`TauCeti.Examples.simultaneousRemainderMatrix_three`, which take the polynomial remainders from
`TauCeti.Examples.remainderMatrix_one_X_sub_one`,
`TauCeti.Examples.remainderMatrix_X_sub_one_X_add_one` and
`TauCeti.Examples.remainderMatrix_X_sub_one_X_sq_add_X_add_one`.

The absolute determinant `δ_N` of the Taylor matrix is `1, 1, 4, 216, 1327104, 99532800000` for
`N = 1, …, 6`, by the product formula `δ_N = ∏_{1 ≤ n < N} D_1(n) D_2(n)`. At `N = 3` this agrees
with the direct computation of `TauCeti.Examples.taylorAbsDet_three`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, Proposition 5.1, (311)–(315), pp. 61–62.
-/

public section

open Polynomial TauCeti CycloCompletion

namespace TauCeti.Examples

/-- The graded comparison matrix of weight one is `[1]`. -/
example : gradedComparisonMatrix ℤ 1 = !![1] := by
  ext r k
  fin_cases r
  rw [gradedComparisonMatrix_apply_eq_mul (m := 1) (j := 0)
    (by rw [listRemainderLabels_divisors_one]; rfl), simultaneousRemainderMatrix_one]
  fin_cases k
  simp [leadingTaylorFactor_def]

/-- The graded comparison matrix of weight two has rows `[1, 1]` and `[2, -2]`: the rows of the
remainder matrix of `E_2`, multiplied by `D_{1,2} = 1` and `D_{2,1} = 2`. -/
theorem gradedComparisonMatrix_two : gradedComparisonMatrix ℤ 2 = !![1, 1; 2, -2] := by
  ext r k
  fin_cases r
  · rw [gradedComparisonMatrix_apply_eq_mul (m := 1) (j := 0)
      (by rw [listRemainderLabels_divisors_two]; rfl), simultaneousRemainderMatrix_two]
    fin_cases k <;> simp [leadingTaylorFactor_def]
  · rw [gradedComparisonMatrix_apply_eq_mul (m := 2) (j := 0)
      (by rw [listRemainderLabels_divisors_two]; rfl), simultaneousRemainderMatrix_two]
    fin_cases k <;> simp [leadingTaylorFactor_def]

/-- The graded comparison matrix of weight three has rows `[2, 2, 2]`, `[3, 0, -3]` and
`[0, 3, -3]`: the rows of the remainder matrix of `E_3`, multiplied by `D_{1,3} = 2` and
`D_{3,1} = 3`. -/
theorem gradedComparisonMatrix_three :
    gradedComparisonMatrix ℤ 3 = !![2, 2, 2; 3, 0, -3; 0, 3, -3] := by
  ext r k
  fin_cases r
  · rw [gradedComparisonMatrix_apply_eq_mul (m := 1) (j := 0)
      (by rw [listRemainderLabels_divisors_three]; rfl), simultaneousRemainderMatrix_three]
    fin_cases k <;> simp [leadingTaylorFactor_def]
  · rw [gradedComparisonMatrix_apply_eq_mul (m := 3) (j := 0)
      (by rw [listRemainderLabels_divisors_three]; rfl), simultaneousRemainderMatrix_three]
    fin_cases k <;> simp [leadingTaylorFactor_def]
  · rw [gradedComparisonMatrix_apply_eq_mul (m := 3) (j := 1)
      (by rw [listRemainderLabels_divisors_three]; rfl), simultaneousRemainderMatrix_three]
    fin_cases k <;> simp [leadingTaylorFactor_def]

/-- The absolute determinant of the graded comparison matrix of weight two is
`D_1(2) D_2(2) = 2 ⋅ 2 = 4`. -/
example : (gradedComparisonMatrix ℤ 2).det.natAbs = 4 := by
  rw [gradedComparisonMatrix_two, Matrix.det_fin_two_of]
  rfl

/-- **The product formula at small precisions.** The absolute determinant `δ_N` of the Taylor
matrix is `1, 1, 4, 216, 1327104, 99532800000` for `N = 1, …, 6`. -/
theorem taylorAbsDet_one_to_six :
    (List.range 6).map (fun N ↦ taylorAbsDet (N + 1)) = [1, 1, 4, 216, 1327104, 99532800000] := by
  simp only [taylorAbsDet_eq_prod_cycloAdjIndex, cycloAdjIndex_def, leadingTaylorFactor_def]
  decide +kernel

/-- **`δ_4 = 216`**: the product `D_1(1) D_2(1) ⋅ D_1(2) D_2(2) ⋅ D_1(3) D_2(3) = 1 ⋅ 4 ⋅ 54` stops
below the precision `4`. -/
example : taylorAbsDet 4 = 216 := by
  simp only [taylorAbsDet_eq_prod_cycloAdjIndex, cycloAdjIndex_def, leadingTaylorFactor_def]
  decide +kernel

/-- The product formula agrees at precision three with the direct computation of the Taylor
matrix. -/
example : taylorAbsDet 3 = 4 := taylorAbsDet_three

end TauCeti.Examples
