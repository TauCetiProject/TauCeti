/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic

import TauCeti.Analysis.Complex.HasPrimitives.Basic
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

Differentiating the variation-of-parameters formulas for `Gi` and `Hi` (DLMF 9.12.4–9.12.5) gives
the same formulas for `Gi′` and `Hi′`, with `Ai′`, `Bi′` in place of `Ai`, `Bi`, because the terms
in which an integral is differentiated cancel. Each formula then follows by solving the two linear
equations for the integrals: their determinant is the Wronskian of `Ai` and `Bi`, which is `1/π`.

## Main results

* `TauCeti.deriv_scorerGi_eq_airy_mul_integral`, `TauCeti.deriv_scorerHi_eq_airy_mul_integral`:
  `Gi′` and `Hi′` by variation of parameters.
* `TauCeti.one_div_three_sub_integral_airyAi`, `TauCeti.two_div_three_add_integral_airyAi`:
  the primitive of `Ai` through `Gi` and through `Hi` (DLMF 9.10.1–9.10.2).
* `TauCeti.integral_airyBi_eq_scorerGi`, `TauCeti.integral_airyBi_eq_scorerHi`: the primitive of
  `Bi` through `Gi` and through `Hi` (DLMF 9.10.3).

## References

* NIST Digital Library of Mathematical Functions, §9.10(i), <https://dlmf.nist.gov/9.10>.

The statements and proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Integrals/Primitives.lean`
(`scorerGiDeriv_variation`, `scorerHiDeriv_variation`, `airyAi_integral_scorerGi`,
`airyAi_integral_scorerHi`, `airyBi_integral_scorer`).
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The derivatives of the Scorer functions by variation of parameters -/

/-- **Variation of parameters for `Gi′`**: with the segment integrals
`∫₀^z f = ∫₀¹ z f(s z) ds`, `Gi′(z) = Bi′(z) (1/3 − ∫₀^z Ai) + Ai′(z) ∫₀^z Bi`. -/
theorem deriv_scorerGi_eq_airy_mul_integral (z : ℂ) :
    deriv scorerGi z = deriv airyBi z * (1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z)) +
      deriv airyAi z * ∫ s : ℝ in 0..1, z * airyBi (s * z) := by
  have h := ((differentiable_airyBi z).hasDerivAt.mul
    ((differentiable_airyAi.hasDerivAt_integral_mul_comp_mul z).const_sub (1 / 3))).add
    ((differentiable_airyAi z).hasDerivAt.mul
      (differentiable_airyBi.hasDerivAt_integral_mul_comp_mul z))
  rw [funext scorerGi_eq_airy_mul_integral]
  refine h.deriv.trans ?_
  ring

/-- **Variation of parameters for `Hi′`**: with the segment integrals
`∫₀^z f = ∫₀¹ z f(s z) ds`, `Hi′(z) = Bi′(z) (2/3 + ∫₀^z Ai) − Ai′(z) ∫₀^z Bi`. -/
theorem deriv_scorerHi_eq_airy_mul_integral (z : ℂ) :
    deriv scorerHi z = deriv airyBi z * (2 / 3 + ∫ s : ℝ in 0..1, z * airyAi (s * z)) -
      deriv airyAi z * ∫ s : ℝ in 0..1, z * airyBi (s * z) := by
  linear_combination deriv_scorerGi z - deriv_scorerGi_eq_airy_mul_integral z

/-! ### The primitives of `Ai` and `Bi` -/

/-- The Wronskian `Ai Bi′ − Ai′ Bi = 1/π`, multiplied by `π`. -/
private theorem pi_mul_wronskian_airyAi_airyBi (z : ℂ) :
    π * (airyAi z * deriv airyBi z - deriv airyAi z * airyBi z) = 1 := by
  rw [wronskian_airyAi_airyBi, mul_inv_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-- The primitive of `Ai` through `Gi` (DLMF 9.10.1): with `∫₀^z Ai = ∫₀¹ z Ai(s z) ds`,
`1/3 − ∫₀^z Ai = π (Ai(z) Gi′(z) − Ai′(z) Gi(z))`. -/
theorem one_div_three_sub_integral_airyAi (z : ℂ) :
    1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z) =
      π * (airyAi z * deriv scorerGi z - deriv airyAi z * scorerGi z) := by
  rw [deriv_scorerGi_eq_airy_mul_integral, scorerGi_eq_airy_mul_integral]
  linear_combination -(1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z)) *
    pi_mul_wronskian_airyAi_airyBi z

/-- The primitive of `Ai` through `Hi` (DLMF 9.10.2): with `∫₀^z Ai = ∫₀¹ z Ai(s z) ds`,
`2/3 + ∫₀^z Ai = π (Ai(z) Hi′(z) − Ai′(z) Hi(z))`. -/
theorem two_div_three_add_integral_airyAi (z : ℂ) :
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
