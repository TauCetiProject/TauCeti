/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Relations
import TauCeti.Analysis.SpecialFunctions.Erf.NormBounds

/-!
# The Fresnel integrals at infinity

As `x → +∞` along the real axis, `C(x) → ½`, `S(x) → ½` and `ℱ(x) → 0`. Hence `ℱ(z)` is the
improper integral `∫_z^∞ e^{πit²/2} dt` for every complex `z`, and `g(z) + i f(z)` is
`e^{−πiz²/2}` times this integral. The integrand has modulus one on the real axis, so the integrals
do not converge absolutely.

The path of integration ends along the positive real axis: `∫_z^∞` is the limit, as the real number
`R` tends to `+∞`, of the integral along the segment from `z` to `R`. For real `z` this is the usual
improper integral over `(z, ∞)`.

The limit of `ℱ` follows from that of `erfc` on the ray `ph ζ = −π/4`, since
`ℱ(x) = ((1 + i)/2) erfc ζ` with `ζ = (√π/2)(1 − i) x`.

## Main results

* `TauCeti.tendsto_fresnelTail_atTop`: `ℱ(x) → 0` as `x → +∞`.
* `TauCeti.tendsto_fresnelC_atTop`, `TauCeti.tendsto_fresnelS_atTop`: DLMF 7.2.9.
* `TauCeti.tendsto_segment_integral_fresnelTail`,
  `TauCeti.tendsto_intervalIntegral_fresnelTail`: DLMF 7.2.6, for complex `z` and for real `x`.
* `TauCeti.tendsto_segment_integral_fresnelAuxG_add_I_mul_fresnelAuxF`: DLMF 7.7.12.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.2(iii)](https://dlmf.nist.gov/7.2.iii),
  7.2.6 and 7.2.9, and [§7.7(ii)](https://dlmf.nist.gov/7.7.ii), 7.7.12.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 2, Ex. 4.3, p. 44.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Real Topology ComplexConjugate

namespace TauCeti

/-! ### Limits along the positive real axis -/

/-- `ℱ(x) → 0` as `x → +∞`. -/
theorem tendsto_fresnelTail_atTop : Tendsto (fun x : ℝ ↦ fresnelTail x) atTop (𝓝 0) := by
  have hc : 0 < √π / 2 := by positivity
  have h (x : ℝ) : fresnelTail x = (1 + I) / 2 *
      Complex.erfc (((√π / 2 : ℝ) * (1 - I)) * x + 0 / x) := by
    rw [fresnelTail_def, fresnelC_add_I_mul_fresnelS, Complex.erfc_def, zero_div, add_zero]
    push_cast
    ring_nf
  simp only [h]
  refine ((Complex.tendsto_erfc_mul_add_div_atTop ?_ ?_ 0).const_mul _).trans_eq (by rw [mul_zero])
  · simp [abs_of_pos hc]
  · refine mul_ne_zero (ofReal_ne_zero.2 hc.ne') fun h ↦ ?_
    simpa using congrArg re h

/-- `C(x) + iS(x) → (1 + i)/2` as `x → +∞`. -/
private theorem tendsto_fresnelC_add_I_mul_fresnelS_atTop :
    Tendsto (fun x : ℝ ↦ fresnelC x + I * fresnelS x) atTop (𝓝 ((1 + I) / 2)) := by
  refine ((tendsto_fresnelTail_atTop.const_sub ((1 + I) / 2)).congr fun x ↦ ?_).trans_eq
    (by rw [sub_zero])
  rw [fresnelTail_def, sub_sub_cancel]

/-- `C(x) − iS(x) → (1 − i)/2` as `x → +∞`. -/
private theorem tendsto_fresnelC_sub_I_mul_fresnelS_atTop :
    Tendsto (fun x : ℝ ↦ fresnelC x - I * fresnelS x) atTop (𝓝 ((1 - I) / 2)) := by
  have h := (continuous_conj.tendsto _).comp tendsto_fresnelC_add_I_mul_fresnelS_atTop
  convert h using 2
  · simp [← fresnelC_conj, ← fresnelS_conj, sub_eq_add_neg]
  · simp [sub_eq_add_neg, map_ofNat]

/-- **DLMF 7.2.9**: `C(x) → ½` as `x → +∞`. -/
theorem tendsto_fresnelC_atTop : Tendsto (fun x : ℝ ↦ fresnelC x) atTop (𝓝 (1 / 2)) := by
  convert (tendsto_fresnelC_add_I_mul_fresnelS_atTop.add
    tendsto_fresnelC_sub_I_mul_fresnelS_atTop).div_const 2 using 2
  · ring
  · ring

/-- **DLMF 7.2.9**: `S(x) → ½` as `x → +∞`. -/
theorem tendsto_fresnelS_atTop : Tendsto (fun x : ℝ ↦ fresnelS x) atTop (𝓝 (1 / 2)) := by
  convert (tendsto_fresnelC_add_I_mul_fresnelS_atTop.sub
    tendsto_fresnelC_sub_I_mul_fresnelS_atTop).div_const (2 * I) using 2
  · field_simp
    ring
  · field_simp
    ring

/-! ### The improper integrals -/

/-- `−ℱ` is a primitive of `e^{πiz²/2}`. -/
private theorem hasDerivAt_neg_fresnelTail (z : ℂ) :
    HasDerivAt (fun z ↦ -fresnelTail z) (cexp (π * I * z ^ 2 / 2)) z := by
  have h := (((hasDerivAt_fresnelC z).add ((hasDerivAt_fresnelS z).const_mul I)).const_sub
    ((1 + I) / 2)).neg
  refine (h.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_deriv ?_
  · simp [fresnelTail_def]
  · rw [show (π : ℂ) * I * z ^ 2 / 2 = π * z ^ 2 / 2 * I by ring, Complex.exp_mul_I]
    ring

/-- **DLMF 7.2.6**: `ℱ(z) = ∫_z^∞ e^{πit²/2} dt` for every complex `z`, where the improper integral
is the limit as `R → +∞` of the integral along the segment from `z` to the real number `R`. -/
theorem tendsto_segment_integral_fresnelTail (z : ℂ) :
    Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..1, (R - z) * cexp (π * I * (z + s * (R - z)) ^ 2 / 2))
      atTop (𝓝 (fresnelTail z)) := by
  have h (R : ℝ) : ∫ s in (0 : ℝ)..1, (R - z) * cexp (π * I * (z + s * (R - z)) ^ 2 / 2) =
      fresnelTail z - fresnelTail R := by
    have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (z₀ := z) (z₁ := R - z)
      (f' := fun w ↦ cexp (π * I * w ^ 2 / 2)) (Continuous.continuousOn (by fun_prop))
      fun s _ ↦ hasDerivAt_neg_fresnelTail _
    simp only [smul_eq_mul, Complex.real_smul, add_sub_cancel] at h
    rw [intervalIntegral.integral_const_mul, h]
    ring
  simp only [h]
  simpa using tendsto_fresnelTail_atTop.const_sub (fresnelTail z)

/-- **DLMF 7.2.6 on the real axis**: `ℱ(x) = ∫ₓ^∞ e^{πit²/2} dt` for real `x`, as the limit of
the integrals over `[x, R]` as `R → +∞`. -/
theorem tendsto_intervalIntegral_fresnelTail (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, cexp (π * I * t ^ 2 / 2)) atTop (𝓝 (fresnelTail x)) := by
  have h (R : ℝ) : ∫ t in x..R, cexp (π * I * t ^ 2 / 2) = fresnelTail x - fresnelTail R := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hasDerivAt_neg_fresnelTail t).comp_ofReal)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  simp only [h]
  simpa using tendsto_fresnelTail_atTop.const_sub (fresnelTail x)

/-- **DLMF 7.7.12**: `g(z) + i f(z) = e^{−πiz²/2} ∫_z^∞ e^{πit²/2} dt` for every complex `z`, where
the improper integral is the limit as `R → +∞` of the integral along the segment from `z` to the
real number `R`. -/
theorem tendsto_segment_integral_fresnelAuxG_add_I_mul_fresnelAuxF (z : ℂ) :
    Tendsto (fun R : ℝ ↦ cexp (-(π * I * z ^ 2 / 2)) *
        ∫ s in (0 : ℝ)..1, (R - z) * cexp (π * I * (z + s * (R - z)) ^ 2 / 2))
      atTop (𝓝 (fresnelAuxG z + I * fresnelAuxF z)) := by
  rw [← exp_mul_fresnelTail]
  exact (tendsto_segment_integral_fresnelTail z).const_mul _

end TauCeti
