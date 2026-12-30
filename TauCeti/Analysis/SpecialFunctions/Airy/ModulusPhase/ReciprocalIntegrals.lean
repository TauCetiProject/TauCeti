/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase
import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase.Identities
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive

/-!
# The Airy phases at `+∞` and the integrals of the reciprocal squared moduli

Let `M = Real.airyModulus`, `N = Real.airyDerivModulus` be the moduli and `θ = Real.airyPhase`,
`φ = Real.airyDerivPhase` the phases of the Airy functions on the real line, so that
`θ′ = −1/(π M²)`, `φ′ = x/(π N²)`, `θ(0) = π/6` and `φ(0) = −π/6`.

On `[0, ∞)` the phases satisfy `0 < θ ≤ π/6` and `−π/6 ≤ φ < 0`, so there they are the principal
arctangents of `Ai/Bi` and `Ai′/Bi′`, and both tend to `0` at `+∞`. Integrating `θ′` and `φ′` gives,
for every real `x`,

`∫ₓ^∞ M(t)⁻² dt = π θ(x)`,  `∫ₓ^∞ t N(t)⁻² dt = −π φ(x)`,

and at `x = 0` the two integrals DLMF 9.11.19

`∫₀^∞ dt/(Ai(t)² + Bi(t)²) = ∫₀^∞ t dt/(Ai′(t)² + Bi′(t)²) = π²/6`.

## Main results

* `Real.airyPhase_le_pi_div_six_iff`: `θ(x) ≤ π/6` exactly for `x ≥ 0`.
* `Real.neg_pi_div_six_le_airyDerivPhase`: `−π/6 ≤ φ` on `ℝ`; `Real.airyDerivPhase_neg`: `φ < 0` on
  `[0, ∞)`.
* `Real.airyPhase_eq_arctan`, `Real.airyDerivPhase_eq_arctan`: `θ = arctan (Ai/Bi)` and
  `φ = arctan (Ai′/Bi′)` on `[0, ∞)`.
* `Real.tendsto_airyPhase_atTop`, `Real.tendsto_airyDerivPhase_atTop`: `θ → 0` and `φ → 0` at `+∞`.
* `Real.integral_Ioi_inv_airyModulus_sq`, `Real.integral_Ioi_div_airyDerivModulus_sq`: the integrals
  of `M⁻²` and `t N⁻²` over `(x, ∞)`, with the integrability in
  `Real.integrableOn_Ioi_inv_airyModulus_sq`, `Real.integrableOn_Ioi_div_airyDerivModulus_sq`.
* `Real.integral_Ioi_zero_inv_airyAi_sq_add_airyBi_sq`,
  `Real.integral_Ioi_zero_div_deriv_airyAi_sq_add_deriv_airyBi_sq`: DLMF 9.11.19.

## References

* NIST Digital Library of Mathematical Functions, §§9.8, 9.11(iv), <https://dlmf.nist.gov/9.8>,
  <https://dlmf.nist.gov/9.11>.

The proof is adapted from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMF/Airy/Products.lean` (`tendsto_airyAi_div_airyBi`, `tendsto_airyAiDeriv_div_airyBiDeriv`,
`airy_modulus_reciprocal_integrals`), where the arctangents of `Ai/Bi` and `Ai′/Bi′` serve as
primitives in place of the phases.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Real Topology

namespace Real

/-! ### The phases on `[0, ∞)` -/

/-- `θ(x) ≤ π/6` exactly for `x ≥ 0`. -/
theorem airyPhase_le_pi_div_six_iff {x : ℝ} : airyPhase x ≤ π / 6 ↔ 0 ≤ x := by
  rw [← airyPhase_zero, strictAnti_airyPhase.le_iff_ge]

/-- `−π/6 ≤ φ(x)` for every real `x`; this is the value `φ(0)`. -/
theorem neg_pi_div_six_le_airyDerivPhase (x : ℝ) : -(π / 6) ≤ airyDerivPhase x := by
  rw [← airyDerivPhase_zero]
  rcases le_total x 0 with hx | hx
  · exact strictAntiOn_airyDerivPhase.antitoneOn hx self_mem_Iic hx
  · exact strictMonoOn_airyDerivPhase.monotoneOn self_mem_Ici hx hx

/-- `φ(x) < 0` for `x ≥ 0`. -/
theorem airyDerivPhase_neg {x : ℝ} (hx : 0 ≤ x) : airyDerivPhase x < 0 := by
  have h0 : airyDerivPhase 0 < 0 := by
    rw [airyDerivPhase_zero, neg_lt_zero]
    positivity
  -- `φ` is continuous and has no zero on `[0, ∞)`, since `Ai′ = N sin φ < 0` there.
  refine isPreconnected_Ici.gt_of_ne differentiable_airyDerivPhase.continuous.continuousOn
    ?_ ⟨0, self_mem_Ici, h0⟩ (mem_Ici.mpr hx)
  intro y hy hy0
  refine (deriv_airyAi_neg hy).ne ?_
  rw [deriv_real_airyAi_eq_derivModulus_mul_sin, hy0, sin_zero, mul_zero]

/-- `θ(x) = arctan (Ai(x)/Bi(x))` for `x ≥ 0`: the integer in DLMF 9.8.4 is `0` there. -/
theorem airyPhase_eq_arctan {x : ℝ} (hx : 0 ≤ x) :
    airyPhase x = arctan (airyAi x / airyBi x) := by
  rw [← tan_airyPhase, arctan_tan]
  · linarith [airyPhase_pos x, pi_pos]
  · linarith [airyPhase_le_pi_div_six_iff.2 hx, pi_pos]

/-- `φ(x) = arctan (Ai′(x)/Bi′(x))` for `x ≥ 0`: the integer in DLMF 9.8.8 is `0` there. -/
theorem airyDerivPhase_eq_arctan {x : ℝ} (hx : 0 ≤ x) :
    airyDerivPhase x = arctan (deriv airyAi x / deriv airyBi x) := by
  rw [← tan_airyDerivPhase, arctan_tan]
  · linarith [neg_pi_div_six_le_airyDerivPhase x, pi_pos]
  · linarith [airyDerivPhase_neg hx, pi_pos]

/-- `θ(x) → 0` as `x → +∞`. -/
theorem tendsto_airyPhase_atTop : Tendsto airyPhase atTop (𝓝 0) := by
  have h := (continuous_arctan.tendsto' 0 0 arctan_zero).comp
    (tendsto_airyAi_atTop.div_atTop tendsto_airyBi_atTop)
  exact h.congr' ((eventually_ge_atTop 0).mono fun x hx ↦ (airyPhase_eq_arctan hx).symm)

/-- `φ(x) → 0` as `x → +∞`. -/
theorem tendsto_airyDerivPhase_atTop : Tendsto airyDerivPhase atTop (𝓝 0) := by
  -- `Ai′ → 0` and `Bi′ → ∞`.
  have h := (continuous_arctan.tendsto' 0 0 arctan_zero).comp
    (tendsto_deriv_airyAi_atTop.div_atTop tendsto_deriv_airyBi_atTop)
  exact h.congr' ((eventually_ge_atTop 0).mono fun x hx ↦ (airyDerivPhase_eq_arctan hx).symm)

/-! ### The integrals of the reciprocal squared moduli -/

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
