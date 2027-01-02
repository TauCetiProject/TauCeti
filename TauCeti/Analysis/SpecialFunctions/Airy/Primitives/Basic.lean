/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real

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

On the real line the segment integral is the interval integral `∫₀^x`, and all four forms
become identities between the real restrictions of the functions.

## Main results

* `TauCeti.one_div_three_sub_integral_airyAi_eq_scorerGi`,
  `TauCeti.two_div_three_add_integral_airyAi_eq_scorerHi`: the primitive of `Ai` through `Gi`
  and through `Hi` (DLMF 9.10.1–9.10.2).
* `TauCeti.integral_airyBi_eq_scorerGi`, `TauCeti.integral_airyBi_eq_scorerHi`: the primitive of
  `Bi` through `Gi` and through `Hi` (DLMF 9.10.3).
* `Real.one_div_three_sub_integral_airyAi_eq_scorerGi`, `Real.integral_airyBi_eq_scorerGi`,
  `Real.two_div_three_add_integral_airyAi_eq_scorerHi`, `Real.integral_airyBi_eq_scorerHi`: the
  forms on the real line, with `∫₀^x Ai` and `∫₀^x Bi` as interval integrals.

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

/-! ### The primitives on the real line -/

/-- At a real point `x` the segment integrals `∫₀¹ x Ai(s x) ds` and `∫₀¹ x Bi(s x) ds` are the
casts of `∫₀^x Ai` and `∫₀^x Bi`. -/
private theorem segment_integral_airy_ofReal (x : ℝ) :
    (∫ s : ℝ in 0..1, (x : ℂ) * airyAi (s * x) = ((∫ t in 0..x, Real.airyAi t : ℝ) : ℂ)) ∧
      ∫ s : ℝ in 0..1, (x : ℂ) * airyBi (s * x) = ((∫ t in 0..x, Real.airyBi t : ℝ) : ℂ) := by
  have h (F : ℂ → ℂ) : ∫ s : ℝ in 0..1, (x : ℂ) * F (s * x) = ∫ t : ℝ in 0..x, F t := by
    rw [intervalIntegral.integral_const_mul]
    simpa using intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun t : ℝ ↦ F t) x
  simp only [h, ← Real.ofReal_real_airyAi, ← Real.ofReal_real_airyBi,
    intervalIntegral.integral_ofReal, and_self]

/-- The primitive of `Ai` through `Gi` on the real line (DLMF 9.10.1). -/
theorem _root_.Real.one_div_three_sub_integral_airyAi_eq_scorerGi (x : ℝ) :
    1 / 3 - ∫ t in 0..x, Real.airyAi t =
      π * (Real.airyAi x * deriv Real.scorerGi x - deriv Real.airyAi x * Real.scorerGi x) := by
  apply ofReal_injective
  simpa only [ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat, ofReal_mul,
    Real.ofReal_real_airyAi, Real.ofReal_deriv_real_airyAi, Real.ofReal_real_scorerGi,
    Real.ofReal_deriv_real_scorerGi, (segment_integral_airy_ofReal x).1] using
    TauCeti.one_div_three_sub_integral_airyAi_eq_scorerGi (x : ℂ)

/-- The primitive of `Ai` through `Hi` on the real line (DLMF 9.10.2):
`2/3 + ∫₀^x Ai = π (Ai(x) Hi′(x) − Ai′(x) Hi(x))`. -/
theorem _root_.Real.two_div_three_add_integral_airyAi_eq_scorerHi (x : ℝ) :
    2 / 3 + ∫ t in 0..x, Real.airyAi t =
      π * (Real.airyAi x * deriv Real.scorerHi x - deriv Real.airyAi x * Real.scorerHi x) := by
  apply ofReal_injective
  simpa only [ofReal_add, ofReal_div, ofReal_ofNat, ofReal_mul, ofReal_sub,
    Real.ofReal_real_airyAi, Real.ofReal_deriv_real_airyAi, Real.scorerHi_ofReal,
    Real.deriv_scorerHi_ofReal, (segment_integral_airy_ofReal x).1] using
    TauCeti.two_div_three_add_integral_airyAi_eq_scorerHi (x : ℂ)

/-- The primitive of `Bi` through `Gi` on the real line (DLMF 9.10.3, first form). -/
theorem _root_.Real.integral_airyBi_eq_scorerGi (x : ℝ) :
    ∫ t in 0..x, Real.airyBi t =
      π * (deriv Real.airyBi x * Real.scorerGi x - Real.airyBi x * deriv Real.scorerGi x) := by
  apply ofReal_injective
  simpa only [ofReal_sub, ofReal_mul, Real.ofReal_real_airyBi, Real.ofReal_deriv_real_airyBi,
    Real.ofReal_real_scorerGi, Real.ofReal_deriv_real_scorerGi, (segment_integral_airy_ofReal x).2]
    using TauCeti.integral_airyBi_eq_scorerGi (x : ℂ)

/-- The primitive of `Bi` through `Hi` on the real line (DLMF 9.10.3):
`∫₀^x Bi = π (Bi(x) Hi′(x) − Bi′(x) Hi(x))`. -/
theorem _root_.Real.integral_airyBi_eq_scorerHi (x : ℝ) :
    ∫ t in 0..x, Real.airyBi t =
      π * (Real.airyBi x * deriv Real.scorerHi x - deriv Real.airyBi x * Real.scorerHi x) := by
  have h := TauCeti.integral_airyBi_eq_scorerHi (x : ℂ)
  rw [(segment_integral_airy_ofReal x).2, ← Real.ofReal_real_airyBi,
    ← Real.ofReal_deriv_real_airyBi, Real.scorerHi_ofReal, Real.deriv_scorerHi_ofReal] at h
  exact_mod_cast h

end TauCeti
