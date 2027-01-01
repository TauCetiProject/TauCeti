/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase
import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase.Identities

/-!
# Integrals of the reciprocal squared Airy moduli

Let `M = Real.airyModulus`, `N = Real.airyDerivModulus` be the moduli and `θ = Real.airyPhase`,
`φ = Real.airyDerivPhase` the phases of the Airy functions on the real line, so that
`θ′ = −1/(π M²)`, `φ′ = x/(π N²)`, `θ(0) = π/6` and `φ(0) = −π/6`.

Both phases tend to `0` at `+∞` by `Real.tendsto_airyPhase_atTop` and
`Real.tendsto_airyDerivPhase_atTop`. Integrating `θ′` and `φ′` gives, for every real `x`,

`∫ₓ^∞ M(t)⁻² dt = π θ(x)`,  `∫ₓ^∞ t N(t)⁻² dt = −π φ(x)`,

and at `x = 0` the two integrals DLMF 9.11.19

`∫₀^∞ dt/(Ai(t)² + Bi(t)²) = ∫₀^∞ t dt/(Ai′(t)² + Bi′(t)²) = π²/6`.

## Main results

* `Real.integral_Ioi_inv_airyModulus_sq`, `Real.integral_Ioi_div_airyDerivModulus_sq`: the integrals
  of `M⁻²` and `t N⁻²` over `(x, ∞)`, with the integrability in
  `Real.integrableOn_Ioi_inv_airyModulus_sq`, `Real.integrableOn_Ioi_div_airyDerivModulus_sq`.
* `Real.integral_Ioi_zero_inv_airyAi_sq_add_airyBi_sq`,
  `Real.integral_Ioi_zero_div_deriv_airyAi_sq_add_deriv_airyBi_sq`: DLMF 9.11.19.

## References

* NIST Digital Library of Mathematical Functions, §§9.8, 9.11(iv), <https://dlmf.nist.gov/9.8>,
  <https://dlmf.nist.gov/9.11>.

The proof is adapted from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMF/Airy/Products.lean` (`airy_modulus_reciprocal_integrals`), where the arctangents of
`Ai/Bi` and `Ai′/Bi′` serve as primitives in place of the phases.
-/

public section

open MeasureTheory Set TauCeti
open scoped Real

namespace Real

/-- `−π θ` is a primitive of `M⁻²`. -/
private theorem hasDerivAt_neg_pi_mul_airyPhase (x : ℝ) :
    HasDerivAt (fun t ↦ -π * airyPhase t) (airyModulus x ^ 2)⁻¹ x := by
  refine ((hasDerivAt_airyPhase x).const_mul (-π)).congr_deriv ?_
  field_simp

/-- `π φ` is a primitive of `t N(t)⁻²`. -/
private theorem hasDerivAt_pi_mul_airyDerivPhase (x : ℝ) :
    HasDerivAt (fun t ↦ π * airyDerivPhase t) (x / airyDerivModulus x ^ 2) x := by
  refine ((hasDerivAt_airyDerivPhase x).const_mul π).congr_deriv ?_
  field_simp

/-- `M⁻²` is integrable on `(x, ∞)` for every real `x`. -/
theorem integrableOn_Ioi_inv_airyModulus_sq (x : ℝ) :
    IntegrableOn (fun t ↦ (airyModulus t ^ 2)⁻¹) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_neg_pi_mul_airyPhase t)
    (fun _ _ ↦ inv_nonneg.2 (sq_nonneg _)) (tendsto_airyPhase_atTop.const_mul (-π))

/-- `∫ₓ^∞ M(t)⁻² dt = π θ(x)` for every real `x`. -/
theorem integral_Ioi_inv_airyModulus_sq (x : ℝ) :
    ∫ t in Ioi x, (airyModulus t ^ 2)⁻¹ = π * airyPhase x := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_neg_pi_mul_airyPhase t)
    (integrableOn_Ioi_inv_airyModulus_sq x) (tendsto_airyPhase_atTop.const_mul (-π))]
  ring

/-- `t N(t)⁻²` is integrable on `(x, ∞)` for every real `x`. -/
theorem integrableOn_Ioi_div_airyDerivModulus_sq (x : ℝ) :
    IntegrableOn (fun t ↦ t / airyDerivModulus t ^ 2) (Ioi x) := by
  have h0 : IntegrableOn (fun t ↦ t / airyDerivModulus t ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_pi_mul_airyDerivPhase t)
      (fun t ht ↦ div_nonneg (mem_Ioi.1 ht).le (sq_nonneg _))
      (tendsto_airyDerivPhase_atTop.const_mul π)
  have hc : Continuous fun t ↦ t / airyDerivModulus t ^ 2 :=
    continuous_id.div (differentiable_airyDerivModulus.continuous.pow 2) fun t ↦
      (pow_pos (airyDerivModulus_pos t) 2).ne'
  exact ((hc.integrableOn_Ioc (a := x) (b := 0)).union h0).mono_set Ioi_subset_Ioc_union_Ioi

/-- `∫ₓ^∞ t N(t)⁻² dt = −π φ(x)` for every real `x`. -/
theorem integral_Ioi_div_airyDerivModulus_sq (x : ℝ) :
    ∫ t in Ioi x, t / airyDerivModulus t ^ 2 = -(π * airyDerivPhase x) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_pi_mul_airyDerivPhase t)
    (integrableOn_Ioi_div_airyDerivModulus_sq x) (tendsto_airyDerivPhase_atTop.const_mul π),
    mul_zero, zero_sub]

/-- **DLMF 9.11.19**, first integral: `∫₀^∞ dt/(Ai(t)² + Bi(t)²) = π²/6`. -/
theorem integral_Ioi_zero_inv_airyAi_sq_add_airyBi_sq :
    ∫ t in Ioi 0, (airyAi t ^ 2 + airyBi t ^ 2)⁻¹ = π ^ 2 / 6 := by
  simp_rw [← airyModulus_sq]
  rw [integral_Ioi_inv_airyModulus_sq, airyPhase_zero]
  ring

/-- **DLMF 9.11.19**, second integral: `∫₀^∞ t dt/(Ai′(t)² + Bi′(t)²) = π²/6`. -/
theorem integral_Ioi_zero_div_deriv_airyAi_sq_add_deriv_airyBi_sq :
    ∫ t in Ioi 0, t / (deriv airyAi t ^ 2 + deriv airyBi t ^ 2) = π ^ 2 / 6 := by
  simp_rw [← airyDerivModulus_sq]
  rw [integral_Ioi_div_airyDerivModulus_sq, airyDerivPhase_zero]
  ring

end Real
