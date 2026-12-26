/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma.Basic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.Complex.AppellHumbert.LatticeSigma
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# The product formula for the Weierstrass `σ` function

For `τ` in the upper half-plane, `q = e^{2π i τ}` and the lattice `ℤ τ + ℤ`, the Weierstrass `σ`
function has the product expansion of Weierstrass and Jacobi

  `σ(z) = (2π i)⁻¹ e^{η(1) z² / 2} (e^{π i z} - e^{-π i z})`
    `∏_{n ≥ 1} (1 - qⁿ e^{2π i z}) (1 - qⁿ e^{-2π i z}) (1 - qⁿ)⁻²`,

where `η(1)` is the quasi-period of `1` (it is the Eisenstein series `G₂(τ)`,
`UpperHalfPlane.quasiPeriod_ω₂_periodPair`). In terms of the theta product
`θ_q(w) = (1 - w) ∏_{n ≥ 1} (1 - qⁿ w) (1 - qⁿ w⁻¹)` (`TauCeti.qTheta`) it reads
`σ(z) = e^{η(1) z² / 2 - π i z} θ_q(e^{2π i z}) / (-2π i ∏_{n ≥ 1} (1 - qⁿ)²)`.

The proof uses the characterisation of `σ` by its quasi-periodicity
(`PeriodPair.eq_deriv_smul_weierstrassSigma`): an entire function `F` with
`F(z + ωᵢ) = -e^{η(ωᵢ) (z + ωᵢ / 2)} F(z)` for both periods is `F′(0) σ`. The function
`F(z) = e^{η(1) z² / 2} θ₁(π z|τ)` (`TauCeti.jacobiThetaOne`) has these factors, by the
quasi-periodicity of `θ₁` (`TauCeti.jacobiThetaOne_add_lattice`) and, for the period `τ`,
Legendre's relation `η(τ) = τ η(1) - 2π i`. Jacobi's triple product for `θ₁`
(`TauCeti.jacobiThetaOne_eq_qTheta_mul_tprod`) and `θ₁′(0|τ)`
(`TauCeti.hasDerivAt_jacobiThetaOne_zero`) then give the formula.

## Main results

* `UpperHalfPlane.weierstrassSigma_periodPair_eq_qTheta`: the product formula, in terms of
  `TauCeti.qTheta`.
* `UpperHalfPlane.weierstrassSigma_periodPair_eq_tprod`: the product formula in its classical
  form.

## References

* S. Lang, *Elliptic Functions*, second edition, Chapter 18, §2.
-/

public section

noncomputable section

open Complex TauCeti
open scoped Real UpperHalfPlane

namespace UpperHalfPlane

variable (τ : ℍ) (η : ℂ)

/-- The quasi-periodicity of `e^{η z² / 2} θ₁(π z|τ)` at the period `1`. -/
private theorem exp_mul_jacobiThetaOne_add_ω₂ (z : ℂ) :
    cexp (η * (z + τ.periodPair.ω₂) ^ 2 / 2) * jacobiThetaOne (π * (z + τ.periodPair.ω₂)) τ =
      -cexp (η * (z + τ.periodPair.ω₂ / 2)) *
        (cexp (η * z ^ 2 / 2) * jacobiThetaOne (π * z) τ) := by
  have he : η * (z + 1) ^ 2 / 2 = η * (z + 1 / 2) + η * z ^ 2 / 2 := by ring
  rw [periodPair_ω₂, mul_add_one, jacobiThetaOne_add_pi, he, exp_add]
  ring

/-- The quasi-periodicity of `e^{η z² / 2} θ₁(π z|τ)` at the period `τ`. -/
private theorem exp_mul_jacobiThetaOne_add_ω₁ (z : ℂ) :
    cexp (η * (z + τ.periodPair.ω₁) ^ 2 / 2) * jacobiThetaOne (π * (z + τ.periodPair.ω₁)) τ =
      -cexp ((τ * η - 2 * π * I) * (z + τ.periodPair.ω₁ / 2)) *
        (cexp (η * z ^ 2 / 2) * jacobiThetaOne (π * z) τ) := by
  have h := jacobiThetaOne_add_lattice (π * z) τ 0 1
  simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul, one_pow, zpow_one, mul_one] at h
  have he : cexp (η * (z + τ) ^ 2 / 2) * (cexp (-(π * I * τ)) * cexp (-(2 * I * (π * z)))) =
      cexp ((τ * η - 2 * π * I) * (z + τ / 2)) * cexp (η * z ^ 2 / 2) := by
    simp only [← exp_add]
    congr 1
    ring
  have hz : π * (z + τ) = π * z + τ * π := by ring
  rw [periodPair_ω₁, hz, h]
  linear_combination (-jacobiThetaOne (π * z) τ) * he

/-- **The product formula for `σ`** (Weierstrass, Jacobi), in terms of the theta product
`θ_q(w) = (1 - w) ∏_{n ≥ 1} (1 - qⁿ w) (1 - qⁿ w⁻¹)`: for the lattice `ℤ τ + ℤ`,
`q = e^{2π i τ}` and every `z ∈ ℂ`,
`σ(z) = e^{η(1) z² / 2 - π i z} θ_q(e^{2π i z}) / (-2π i ∏_{n ≥ 1} (1 - qⁿ)²)`,
where `η(1)` is the quasi-period of `1`. -/
theorem weierstrassSigma_periodPair_eq_qTheta (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      cexp (τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩ * z ^ 2 / 2 - π * I * z) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) /
      (-(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) := by
  set η := τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  set P := ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) with hPdef
  have hP : P ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero (norm_exp_two_pi_I_lt_one τ)
  -- `F(z) = e^{η z² / 2} θ₁(π z|τ)` has the two quasi-periodicity factors of `σ`, using
  -- `η(τ) = τ η(1) - 2π i` for the period `τ`, and `F′(0) = π θ₁′(0|τ)`
  have hd : HasDerivAt (fun z ↦ cexp (η * z ^ 2 / 2) * jacobiThetaOne (π * z) τ)
      (2 * cexp (π * I * τ / 4) * P ^ 3 * π) 0 :=
    (((by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (η * z ^ 2 / 2)) 0).hasDerivAt.mul
      ((hasDerivAt_jacobiThetaOne_zero hτ).comp_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)) (by simp))).congr_deriv
      (by simp [jacobiThetaOne_zero, hPdef])
  have h := congrFun (τ.periodPair.eq_deriv_smul_weierstrassSigma
    (F := fun z ↦ cexp (η * z ^ 2 / 2) * jacobiThetaOne (π * z) τ)
    ((by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (η * z ^ 2 / 2)).mul
      ((differentiable_jacobiThetaOne hτ).comp (by fun_prop)))
    (fun z ↦ by rw [quasiPeriod_ω₁_periodPair]; exact exp_mul_jacobiThetaOne_add_ω₁ τ η z)
    (exp_mul_jacobiThetaOne_add_ω₂ τ η)) z
  -- the arguments `2 i (π z)` and `i (π z)` of the triple product, in the form of the statement
  have h₂ : 2 * I * (π * z) = 2 * π * I * z := by ring
  have h₁ : I * (π * z) = π * I * z := by ring
  rw [hd.deriv, Pi.smul_apply, smul_eq_mul, jacobiThetaOne_eq_qTheta_mul_tprod _ hτ, h₂, exp_sub,
    h₁, ← hPdef] at h
  rw [eq_div_iff (by simp [hP, Real.pi_ne_zero, I_ne_zero]), exp_sub]
  -- cancel the nonzero factor `i e^{π i τ / 4} ∏_{n ≥ 1} (1 - qⁿ)` of `F′(0)`
  refine mul_left_cancel₀ (by simp [hP, I_ne_zero] : I * cexp (π * I * τ / 4) * P ≠ 0) ?_
  linear_combination (-1 : ℂ) * h -
    2 * π * cexp (π * I * τ / 4) * P ^ 3 * τ.periodPair.weierstrassSigma z * I_sq

/-- **The product formula for `σ`** in its classical form: for the lattice `ℤ τ + ℤ`,
`q = e^{2π i τ}` and every `z ∈ ℂ`,
`σ(z) = (2π i)⁻¹ e^{η(1) z² / 2} (e^{π i z} - e^{-π i z})`
`∏_{n ≥ 1} (1 - qⁿ e^{2π i z}) (1 - qⁿ e^{-2π i z}) / ∏_{n ≥ 1} (1 - qⁿ)²`,
where `η(1)` is the quasi-period of `1`. -/
theorem weierstrassSigma_periodPair_eq_tprod (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      (2 * π * I)⁻¹ * cexp (τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩ * z ^ 2 / 2) *
        (cexp (π * I * z) - cexp (-(π * I * z))) *
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
          (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * z)))) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2 := by
  rw [weierstrassSigma_periodPair_eq_qTheta, TauCeti.qTheta_def, ← exp_neg]
  generalize (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
    (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * z)))) = P
  rw [exp_sub, exp_neg, exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq z]
  field_simp
  ring

end UpperHalfPlane
