/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Checks for the pseudo-hyperbolic identity

At `z = 1/2` and `w = -1/2`, the pseudo-hyperbolic expression is
`|(1/2 + 1/2) / (1 + 1/4)| = 4/5`, and both sides of the pseudo-hyperbolic identity
`TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero` equal `9/25`
(`TauCeti.Examples.PseudoHyperbolic.pseudoHyperbolicExpr_half_neg_half`,
`TauCeti.Examples.PseudoHyperbolic.one_sub_pseudoHyperbolicExpr_sq_half_neg_half`,
`TauCeti.Examples.PseudoHyperbolic.defect_ratio_half_neg_half`).
-/

public section

open Complex
open scoped ComplexConjugate

namespace TauCeti.Examples.PseudoHyperbolic

/-- At `z = 1/2` and `w = -1/2` the pseudo-hyperbolic expression is `4/5`. -/
theorem pseudoHyperbolicExpr_half_neg_half :
    pseudoHyperbolicExpr (1 / 2) (-1 / 2) = 4 / 5 := by
  rw [pseudoHyperbolicExpr_def]
  norm_num [map_ofNat, Complex.norm_def, Complex.normSq_apply]

/-- At `z = 1/2` and `w = -1/2`, the defect `1 - p ^ 2` is `9/25`. -/
theorem one_sub_pseudoHyperbolicExpr_sq_half_neg_half :
    1 - pseudoHyperbolicExpr (1 / 2) (-1 / 2) ^ 2 = 9 / 25 := by
  rw [pseudoHyperbolicExpr_half_neg_half]
  norm_num

/-- At `z = 1/2` and `w = -1/2`, the right side of the pseudo-hyperbolic identity is `9/25`. -/
theorem defect_ratio_half_neg_half :
    (1 - ‖(1 / 2 : ℂ)‖ ^ 2) * (1 - ‖(-1 / 2 : ℂ)‖ ^ 2) /
      ‖1 - conj (-1 / 2 : ℂ) * (1 / 2)‖ ^ 2 = 9 / 25 := by
  norm_num [map_ofNat, Complex.norm_def, Complex.normSq_apply]

end TauCeti.Examples.PseudoHyperbolic
