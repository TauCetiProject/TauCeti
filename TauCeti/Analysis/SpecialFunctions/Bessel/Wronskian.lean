/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Wronskians of the Bessel functions `J_ν` and `Y_ν`

The Wronskian `𝒲{f, g} = f g′ − f′ g` of two solutions of Bessel's equation
`z² w'' + z w′ + (z² − ν²) w = 0` is `C / z` for a constant `C`. This file computes it for the
pairs `J_ν, J_{−ν}` and `J_ν, Y_ν` on the slit plane:

* `𝒲{J_ν, J_{−ν}} = −2 sin(νπ)/(πz)` (DLMF 10.5.1), so `J_ν` and `J_{−ν}` are linearly
  independent exactly when `ν` is not an integer;
* `𝒲{J_ν, Y_ν} = 2/(πz)` (DLMF 10.5.2), so `J_ν` and `Y_ν` are linearly independent for every
  order `ν`.

Both are first proved in the derivative-free cross-product forms
`J_ν J_{−ν−1} + J_{ν+1} J_{−ν} = −2 sin(νπ)/(πz)` (DLMF 10.5.3) and
`J_{ν+1} Y_ν − J_ν Y_{ν+1} = 2/(πz)` (DLMF 10.5.4), which hold at every `z`, the value at `z = 0`
being `0` on both sides. The first is the product identity
`₀F₁(; b; x) ₀F₁(; 1 − b; x) − x ₀F₁(; b + 1; x) ₀F₁(; 2 − b; x) = Γ(b)⁻¹ Γ(1 − b)⁻¹` at
`b = ν + 1`, followed by the reflection formula for `Γ`. The second follows from the first off the
integers, by the definition of `Y_ν`, and at the integers by continuity in the order, since
`ν ↦ J_ν(z)` and `ν ↦ Y_ν(z)` are entire. The derivative recurrences
`J_ν′ = (ν/z) J_ν − J_{ν+1}` and `Y_ν′ = (ν/z) Y_ν − Y_{ν+1}` turn the cross products into
Wronskians.

This route follows B. Braams' `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Bessel/Basic/WeberAndHankel.lean`, where the same `₀F₁` product identity
(`besselWronskianSeries_eq`) gives `wronskian_besselJ_neg` (10.5.1) and
`wronskian_besselJ_besselY` (10.5.2).

## Main results

* `Complex.besselJ_mul_besselJ_neg_sub_one_add`: `J_ν J_{−ν−1} + J_{ν+1} J_{−ν} = −2 sin(νπ)/(πz)`
  (DLMF 10.5.3), for every `ν` and `z`.
* `Complex.besselJ_mul_deriv_besselJ_neg_sub`: `𝒲{J_ν, J_{−ν}} = −2 sin(νπ)/(πz)` on the slit plane
  (DLMF 10.5.1).
* `Complex.besselJ_add_one_mul_besselY_sub`: `J_{ν+1} Y_ν − J_ν Y_{ν+1} = 2/(πz)` (DLMF 10.5.4),
  for every `ν` and `z`.
* `Complex.besselJ_mul_deriv_besselY_sub`: `𝒲{J_ν, Y_ν} = 2/(πz)` on the slit plane (DLMF 10.5.2).

## References

* *NIST Digital Library of Mathematical Functions*, §10.5, <https://dlmf.nist.gov/10.5>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.7)–(9.8) and Exercises 9.1–9.2.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (5.9.1)–(5.9.4).
-/

public section

noncomputable section

open scoped Real

namespace Complex

/-- **DLMF 10.5.3**: `J_ν(z) J_{−ν−1}(z) + J_{ν+1}(z) J_{−ν}(z) = −2 sin(νπ)/(πz)`, for every order
`ν` and every `z`; at `z = 0` both sides vanish. -/
theorem besselJ_mul_besselJ_neg_sub_one_add (ν z : ℂ) :
    besselJ ν z * besselJ (-ν - 1) z + besselJ (ν + 1) z * besselJ (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [besselJ_zero, mul_zero, div_zero]
    split_ifs <;> simp_all
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hp₁ : (z / 2) ^ ν * (z / 2) ^ (-ν - 1) = 2 / z := by
    rw [← cpow_add _ _ hz2, show ν + (-ν - 1) = -1 by ring, cpow_neg_one, inv_div]
  have hp₂ : (z / 2) ^ (ν + 1) * (z / 2) ^ (-ν) = 2 / z * (z / 2) ^ 2 := by
    rw [← cpow_add _ _ hz2, add_neg_cancel_comm, cpow_one]
    field_simp
  -- The product identity of `₀F₁` at `b = ν + 1`, and the reflection formula for `Γ`.
  have hF := regularizedHGFun_zero_singleton_mul_sub_mul (ν + 1) (-(z / 2) ^ 2)
  rw [show 1 - (ν + 1) = -ν by ring, show ν + 1 + 1 = ν + 2 by ring,
    show 2 - (ν + 1) = 1 - ν by ring] at hF
  have hΓ := inv_Gamma_mul_inv_Gamma_one_sub (ν + 1)
  rw [show 1 - (ν + 1) = -ν by ring, mul_add, mul_one, sin_add_pi, mul_comm (π : ℂ)] at hΓ
  simp only [besselJ_def]
  rw [show -ν - 1 + 1 = -ν by ring, show ν + 1 + 1 = ν + 2 by ring,
    show -ν + 1 = 1 - ν by ring]
  linear_combination
    regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) * regularizedHGFun 0 {-ν} (-(z / 2) ^ 2) * hp₁ +
      regularizedHGFun 0 {ν + 2} (-(z / 2) ^ 2) * regularizedHGFun 0 {1 - ν} (-(z / 2) ^ 2) * hp₂ +
      2 / z * hF + 2 / z * hΓ

/-- **DLMF 10.5.1**, the Wronskian
`𝒲{J_ν, J_{−ν}} = J_ν J′_{−ν} − J′_ν J_{−ν} = −2 sin(νπ)/(πz)` on the slit plane. -/
theorem besselJ_mul_deriv_besselJ_neg_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselJ (-ν)) z - deriv (besselJ ν) z * besselJ (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  rw [(hasDerivAt_besselJ' (-ν) hz).deriv, deriv_besselJ ν hz,
    ← besselJ_mul_besselJ_neg_sub_one_add ν z]
  ring

/-- **DLMF 10.5.4**: `J_{ν+1}(z) Y_ν(z) − J_ν(z) Y_{ν+1}(z) = 2/(πz)`, for every order `ν` and
every `z`; at `z = 0` both sides vanish. -/
theorem besselJ_add_one_mul_besselY_sub (ν z : ℂ) :
    besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z = 2 / (π * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  -- Both sides are continuous in the order, and agree off the integers by DLMF 10.5.3.
  have hJ := differentiable_besselJ_left hz
  have hY := differentiable_besselY_left hz
  have h₁ := (differentiable_id (𝕜 := ℂ)).add_const (1 : ℂ)
  have hf : Continuous fun ν => besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z :=
    ((hJ.comp h₁).continuous.mul hY.continuous).sub (hJ.continuous.mul (hY.comp h₁).continuous)
  refine congrFun (hf.ext_on dense_integerComplement continuous_const fun c hc => ?_) ν
  have hc' : ∀ n : ℤ, c ≠ n := fun n hn => (mem_integerComplement_iff.mp hc) ⟨n, hn.symm⟩
  have hs : sin (c * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hc
  have hW := besselJ_mul_besselJ_neg_sub_one_add c z
  dsimp only
  rw [besselY_eq_div_sin hc', besselY_add_one_eq_div_sin hc']
  have hπz : (π : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz
  rw [eq_div_iff hπz] at hW
  field_simp
  linear_combination -hW

/-- **DLMF 10.5.2**, the Wronskian `𝒲{J_ν, Y_ν} = J_ν Y′_ν − J′_ν Y_ν = 2/(πz)` on the slit plane,
for every complex order `ν`. -/
theorem besselJ_mul_deriv_besselY_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselY ν) z - deriv (besselJ ν) z * besselY ν z = 2 / (π * z) := by
  rw [deriv_besselY ν hz, deriv_besselJ ν hz, ← besselJ_add_one_mul_besselY_sub ν z]
  ring

end Complex
