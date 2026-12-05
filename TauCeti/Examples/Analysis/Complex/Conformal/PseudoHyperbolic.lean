/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Checks for the pseudo-hyperbolic identity

At `ρ₁ = ρ₂ = 1/2` and `u = 1`, the concatenated ratio `(u ρ₂ + ρ₁) / (1 + u ρ₂ conj ρ₁)` is
`(1/2 + 1/2) / (1 + 1/4) = 4/5`, and both sides of the pseudo-hyperbolic identity
`TauCeti.one_sub_norm_sq_add_div_one_add_mul_conj` equal `9/25`
(`TauCeti.Examples.PseudoHyperbolic.concat_half_half`,
`TauCeti.Examples.PseudoHyperbolic.one_sub_norm_sq_concat_half_half`,
`TauCeti.Examples.PseudoHyperbolic.defect_ratio_half_half`).
-/

public section

open Complex
open scoped ComplexConjugate

namespace TauCeti.Examples.PseudoHyperbolic

/-- At `ρ₁ = ρ₂ = 1/2` and `u = 1` the concatenated ratio is `4/5`. -/
theorem concat_half_half :
    ((1 : ℂ) * (1 / 2) + 1 / 2) / (1 + 1 * (1 / 2) * conj (1 / 2 : ℂ)) = 4 / 5 := by
  norm_num [map_ofNat]

/-- At `ρ₁ = ρ₂ = 1/2` and `u = 1`, the defect of the concatenated ratio is `9/25`. -/
theorem one_sub_norm_sq_concat_half_half :
    1 - ‖((1 : ℂ) * (1 / 2) + 1 / 2) / (1 + 1 * (1 / 2) * conj (1 / 2 : ℂ))‖ ^ 2 = 9 / 25 := by
  norm_num [map_ofNat, Complex.norm_def, Complex.normSq_apply]

/-- At `ρ₁ = ρ₂ = 1/2` and `u = 1`, the right side of the pseudo-hyperbolic identity is `9/25`. -/
theorem defect_ratio_half_half :
    (1 - ‖(1 / 2 : ℂ)‖ ^ 2) * (1 - ‖(1 / 2 : ℂ)‖ ^ 2) /
      ‖1 + 1 * (1 / 2 : ℂ) * conj (1 / 2 : ℂ)‖ ^ 2 = 9 / 25 := by
  norm_num [map_ofNat, Complex.norm_def, Complex.normSq_apply]

end TauCeti.Examples.PseudoHyperbolic
