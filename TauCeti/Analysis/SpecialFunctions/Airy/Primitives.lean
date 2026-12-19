/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic

import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Values

/-!
# Primitives of the Airy functions through the Scorer functions

The primitives of `Ai` and `Bi` that vanish at the origin are the segment integrals
`∫₀^z f = ∫₀¹ z f(s z) ds`. This file writes them in closed form through the Scorer functions
`Gi` and `Hi`, for every complex `z` (DLMF 9.10.1–9.10.3):

* `1/3 − ∫₀^z Ai = π (Ai(z) Gi′(z) − Ai′(z) Gi(z))`;
* `2/3 + ∫₀^z Ai = π (Ai(z) Hi′(z) − Ai′(z) Hi(z))`;
* `∫₀^z Bi = π (Bi′(z) Gi(z) − Bi(z) Gi′(z)) = π (Bi(z) Hi′(z) − Bi′(z) Hi(z))`.

The variation-of-parameters formulas for `Gi`, `Hi`, `Gi′` and `Hi′`
(`TauCeti.scorerGi_eq_airy_mul_integral` and its companions in
`TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Values`) are two linear equations for the two
integrals. Each formula follows by solving them: their determinant is the Wronskian of `Ai` and
`Bi`, and `π 𝒲{Ai, Bi} = 1` (`TauCeti.pi_mul_wronskian_airyAi_airyBi`).

## Main results

* `TauCeti.one_div_three_sub_integral_airyAi_eq_scorerGi`,
  `TauCeti.two_div_three_add_integral_airyAi_eq_scorerHi`: the primitive of `Ai` through `Gi`
  and through `Hi` (DLMF 9.10.1–9.10.2).
* `TauCeti.integral_airyBi_eq_scorerGi`, `TauCeti.integral_airyBi_eq_scorerHi`: the primitive of
  `Bi` through `Gi` and through `Hi` (DLMF 9.10.3).

## References

* NIST Digital Library of Mathematical Functions, §9.10(i), <https://dlmf.nist.gov/9.10>.

The statements and proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Integrals/Primitives.lean`
(`airyAi_integral_scorerGi`, `airyAi_integral_scorerHi`, `airyBi_integral_scorer`).
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The primitives of `Ai` and `Bi` -/

/-- The primitive of `Ai` through `Gi` (DLMF 9.10.1): with `∫₀^z Ai = ∫₀¹ z Ai(s z) ds`,
`1/3 − ∫₀^z Ai = π (Ai(z) Gi′(z) − Ai′(z) Gi(z))`. -/
theorem one_div_three_sub_integral_airyAi_eq_scorerGi (z : ℂ) :
    1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z) =
      π * (airyAi z * deriv scorerGi z - deriv airyAi z * scorerGi z) := by
  rw [deriv_scorerGi_eq_airy_mul_integral, scorerGi_eq_airy_mul_integral]
  linear_combination -(1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z)) *
    pi_mul_wronskian_airyAi_airyBi z

/-- The primitive of `Ai` through `Hi` (DLMF 9.10.2): with `∫₀^z Ai = ∫₀¹ z Ai(s z) ds`,
`2/3 + ∫₀^z Ai = π (Ai(z) Hi′(z) − Ai′(z) Hi(z))`. -/
theorem two_div_three_add_integral_airyAi_eq_scorerHi (z : ℂ) :
    2 / 3 + ∫ s : ℝ in 0..1, z * airyAi (s * z) =
      π * (airyAi z * deriv scorerHi z - deriv airyAi z * scorerHi z) := by
  rw [deriv_scorerHi_eq_airy_mul_integral, scorerHi_eq_airy_mul_integral]
  linear_combination -(2 / 3 + ∫ s : ℝ in 0..1, z * airyAi (s * z)) *
    pi_mul_wronskian_airyAi_airyBi z

/-- The primitive of `Bi` through `Gi` (DLMF 9.10.3, first form): with
`∫₀^z Bi = ∫₀¹ z Bi(s z) ds`, `∫₀^z Bi = π (Bi′(z) Gi(z) − Bi(z) Gi′(z))`. -/
theorem integral_airyBi_eq_scorerGi (z : ℂ) :
    ∫ s : ℝ in 0..1, z * airyBi (s * z) =
      π * (deriv airyBi z * scorerGi z - airyBi z * deriv scorerGi z) := by
  rw [deriv_scorerGi_eq_airy_mul_integral, scorerGi_eq_airy_mul_integral]
  linear_combination -(∫ s : ℝ in 0..1, z * airyBi (s * z)) * pi_mul_wronskian_airyAi_airyBi z

/-- The primitive of `Bi` through `Hi` (DLMF 9.10.3, second form): with
`∫₀^z Bi = ∫₀¹ z Bi(s z) ds`, `∫₀^z Bi = π (Bi(z) Hi′(z) − Bi′(z) Hi(z))`. -/
theorem integral_airyBi_eq_scorerHi (z : ℂ) :
    ∫ s : ℝ in 0..1, z * airyBi (s * z) =
      π * (airyBi z * deriv scorerHi z - deriv airyBi z * scorerHi z) := by
  rw [deriv_scorerHi_eq_airy_mul_integral, scorerHi_eq_airy_mul_integral]
  linear_combination -(∫ s : ℝ in 0..1, z * airyBi (s * z)) * pi_mul_wronskian_airyAi_airyBi z

end TauCeti
