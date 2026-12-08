/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.Complex.AppellHumbert.LatticeSigma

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
`F(z) = e^{η(1) z² / 2 - π i z} θ_q(e^{2π i z})` has these factors: for the period `1` directly,
for the period `τ` by `θ_q(q w) = -w⁻¹ θ_q(w)` and Legendre's relation `η(τ) = τ η(1) - 2π i`.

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

open Complex
open scoped Real UpperHalfPlane

namespace UpperHalfPlane

variable (τ : ℍ) (η : ℂ)

/-- The entire function `e^{η z² / 2 - π i z} θ_q(e^{2π i z})` for `q = e^{2π i τ}`; for `η` the
quasi-period of `1` it is a multiple of the Weierstrass `σ` function of `ℤ τ + ℤ`. -/
private def sigmaNumerator (z : ℂ) : ℂ :=
  cexp (η * z ^ 2 / 2 - π * I * z) * TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z))

/-- The numerator is entire. -/
private theorem differentiable_sigmaNumerator : Differentiable ℂ (sigmaNumerator τ η) :=
  (by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (η * z ^ 2 / 2 - π * I * z)).mul
    (TauCeti.differentiable_qTheta_exp (norm_exp_two_pi_I_lt_one τ))

/-- The derivative of the numerator at `0` is `-2π i ∏_{n ≥ 1} (1 - qⁿ)²`. -/
private theorem hasDerivAt_sigmaNumerator_zero :
    HasDerivAt (sigmaNumerator τ η)
      (-(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) 0 :=
  (((by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (η * z ^ 2 / 2 - π * I * z))
    0).hasDerivAt.mul
    (TauCeti.hasDerivAt_qTheta_exp_zero (norm_exp_two_pi_I_lt_one τ))).congr_deriv (by simp)

/-- The quasi-periodicity of the numerator at the period `1`. -/
private theorem sigmaNumerator_add_one (z : ℂ) :
    sigmaNumerator τ η (z + τ.periodPair.ω₂) =
      -cexp (η * (z + τ.periodPair.ω₂ / 2)) * sigmaNumerator τ η z := by
  rw [periodPair_ω₂]
  have hw : cexp (2 * π * I * (z + 1)) = cexp (2 * π * I * z) := by
    simpa only [mul_add, mul_one] using exp_periodic (2 * π * I * z)
  have hexp : η * (z + 1) ^ 2 / 2 - π * I * (z + 1) =
      η * (z + 1 / 2) + (η * z ^ 2 / 2 - π * I * z) - π * I := by
    ring
  have he : cexp (η * (z + 1) ^ 2 / 2 - π * I * (z + 1)) =
      -cexp (η * (z + 1 / 2)) * cexp (η * z ^ 2 / 2 - π * I * z) := by
    rw [hexp, exp_sub_pi_mul_I, exp_add, neg_mul]
  rw [sigmaNumerator, sigmaNumerator, hw, he, mul_assoc]

/-- The quasi-periodicity of the numerator at the period `τ`, by `θ_q(q w) = -w⁻¹ θ_q(w)`. -/
private theorem sigmaNumerator_add_self (z : ℂ) :
    sigmaNumerator τ η (z + τ.periodPair.ω₁) =
      -cexp ((τ * η - 2 * π * I) * (z + τ.periodPair.ω₁ / 2)) * sigmaNumerator τ η z := by
  rw [periodPair_ω₁]
  have hw : cexp (2 * π * I * (z + τ)) = cexp (2 * π * I * τ) * cexp (2 * π * I * z) := by
    rw [← exp_add]
    congr 1
    ring
  have he : cexp (η * (z + τ) ^ 2 / 2 - π * I * (z + τ)) * cexp (-(2 * π * I * z)) =
      cexp ((τ * η - 2 * π * I) * (z + τ / 2)) * cexp (η * z ^ 2 / 2 - π * I * z) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  rw [sigmaNumerator, sigmaNumerator, hw,
    TauCeti.qTheta_mul_left (norm_exp_two_pi_I_lt_one τ) (exp_ne_zero _) (exp_ne_zero _),
    ← exp_neg]
  linear_combination (-TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z))) * he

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
  have hne : -(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2 ≠ 0 :=
    mul_ne_zero (by simp [Real.pi_ne_zero, I_ne_zero])
      (pow_ne_zero _ (TauCeti.tprod_one_sub_pow_ne_zero (norm_exp_two_pi_I_lt_one τ)))
  -- the two quasi-periodicity factors of `σ`, using `η(τ) = τ η(1) - 2π i` for the period `τ`
  have h := congrFun (τ.periodPair.eq_deriv_smul_weierstrassSigma
    (differentiable_sigmaNumerator τ η)
    (fun z ↦ by rw [quasiPeriod_ω₁_periodPair]; exact sigmaNumerator_add_self τ η z)
    (sigmaNumerator_add_one τ η)) z
  rw [(hasDerivAt_sigmaNumerator_zero τ η).deriv, Pi.smul_apply, smul_eq_mul] at h
  rw [eq_div_iff hne, mul_comm]
  simpa only [sigmaNumerator] using h.symm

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
  have h₂ : cexp (2 * π * I * z) = cexp (π * I * z) ^ 2 := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [weierstrassSigma_periodPair_eq_qTheta, TauCeti.qTheta_def, ← exp_neg]
  generalize (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
    (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * z)))) = P
  rw [exp_sub, exp_neg, h₂]
  field_simp
  ring

end UpperHalfPlane
