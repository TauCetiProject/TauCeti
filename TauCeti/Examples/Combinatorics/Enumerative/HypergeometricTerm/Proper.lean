/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Proper

/-!
# Checks for proper hypergeometric terms

Over `ℚ`, the data `P = 1`, numerator `(1, 0, 0)`, denominators `(0, 1, 0)` and `(1, -1, 0)`,
base `1`, describe the binomial coefficient `n! / (k! (n - k)!)`. Its shift ratios are
`ρ(1, 0) = (n + 1) / (n - k + 1)` and `ρ(0, 1) = (n - k) / (k + 1)`, the shift quotients of
`C(n, k)`. The affine forms are checked on two instances, one of them a negative control for the
order of the coordinates, and the data `P = 1` without factorials and with base `0` show that
`ProperHypergeometricTerm.shiftRatio_ne_zero` needs `z ≠ 0` when `t ≠ 0`.
-/

open MvPolynomial

namespace TauCeti.ProperHypergeometricChecks

open ProperHypergeometricTerm

/-- `linearForm (1, -1, 0) = n - k`. -/
example : linearForm ((1, -1, 0) : ℤ × ℤ × ℚ) = X 0 - X 1 := by
  simp [linearForm_def, sub_eq_add_neg]

/-- `linearForm (1, 0, 0) = n`, not `k`. -/
example : linearForm ((1, 0, 0) : ℤ × ℤ × ℚ) = X 0 := by
  simp [linearForm_def]

/-- `a n + b k + c` at `(n, k) = (1, -1)` for `(a, b, c) = (2, 3, 5)` is `2 - 3 + 5 = 4`. -/
example : evalNK 1 (-1) (linearForm ((2, 3, 5) : ℤ × ℤ × ℚ)) = 4 := by
  norm_num

/-- For the binomial data, `ρ(1, 0) = (n + 1) / (n - k + 1)`. -/
example :
    let u : MvPolynomial (Fin 2) ℚ → RatFunc₂ ℚ := algebraMap _ _
    let F : ProperHypergeometricTerm ℚ := ⟨1, {(1, 0, 0)}, {(0, 1, 0), (1, -1, 0)}, 1⟩
    F.shiftRatio 1 0 = u (X 0 + 1) / u (X 0 - X 1 + 1) := by
  simp [shiftRatio_def, factorialShiftRatio_def, linearForm_def]
  ring

/-- For the binomial data, `ρ(0, 1) = (n - k) / (k + 1)`. -/
example :
    let u : MvPolynomial (Fin 2) ℚ → RatFunc₂ ℚ := algebraMap _ _
    let F : ProperHypergeometricTerm ℚ := ⟨1, {(1, 0, 0)}, {(0, 1, 0), (1, -1, 0)}, 1⟩
    F.shiftRatio 0 1 = u (X 0 - X 1) / u (X 1 + 1) := by
  simp [shiftRatio_def, factorialShiftRatio_def, linearForm_def]
  ring

/-- With `P = 1`, no factorials and `z = 0`, the shift ratio `ρ(0, 1)` vanishes although
`P ≠ 0`. -/
example : (⟨1, 0, 0, 0⟩ : ProperHypergeometricTerm ℚ).shiftRatio 0 1 = 0 :=
  shiftRatio_eq_zero_iff.2 (Or.inr ⟨rfl, one_ne_zero⟩)

end TauCeti.ProperHypergeometricChecks
