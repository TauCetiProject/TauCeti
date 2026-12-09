/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma.Product
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Siegel functions through the Weierstrass `σ` function

For `r = (r₁, r₂) ∈ ℝ²`, `τ` in the upper half-plane, `q = e^{2π i τ}` and `z = r₁ τ + r₂`, the
Siegel function is a multiple of the Weierstrass `σ` function of the lattice `ℤ τ + ℤ`:

  `g_r(τ) = 2π i η_D(τ)² e^{-η(z) z / 2} σ(z)`,

where `η_D(τ) = e^{2π i τ / 24} ∏_{n ≥ 1} (1 - qⁿ)` is the Dedekind eta function
(`ModularForm.eta`, `TauCeti.ModularForm.eta_eq_exp_mul_tprod`), so that
`η_D(τ)² = e^{π i τ / 6} ∏_{n ≥ 1} (1 - qⁿ)²`, and `η(z) = r₁ η(τ) + r₂ η(1)` is the `ℝ`-linear
extension of the quasi-period map. It follows from the product defining `g_r`
(`TauCeti.ModularForm.siegelFunction_eq_qTheta`), the product formula for `σ`
(`UpperHalfPlane.weierstrassSigma_periodPair_eq_qTheta`) and Legendre's relation
`η(τ) = τ η(1) - 2π i` (`UpperHalfPlane.quasiPeriod_ω₁_periodPair`).

## Main results

* `TauCeti.ModularForm.siegelFunction_eq_weierstrassSigma`: the Siegel function in terms of `σ`.

## References

* D. Kubert and S. Lang, *Modular Units* (Klein forms and Siegel functions).
-/

public section

open Complex
open scoped Real UpperHalfPlane ModularForm

namespace TauCeti.ModularForm

/-- **The Siegel function through the Weierstrass `σ` function.** For `r = (r₁, r₂) ∈ ℝ²`, `τ` in
the upper half-plane, `q = e^{2π i τ}` and `z = r₁ τ + r₂`,
`g_r(τ) = 2π i η_D(τ)² e^{-η(z) z / 2} σ(z)`, where `η_D` is the Dedekind eta function, `σ` is
the Weierstrass sigma function of `ℤ τ + ℤ` and `η(z) = r₁ η(τ) + r₂ η(1)` extends its
quasi-period map `ℝ`-linearly. -/
theorem siegelFunction_eq_weierstrassSigma (r : Fin 2 → ℝ) (τ : ℍ) :
    siegelFunction r τ = 2 * π * I * η τ ^ 2 *
      cexp (-(((r 0 : ℂ) * τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₁_mem_lattice⟩ +
        (r 1 : ℂ) * τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩) *
          ((r 0 : ℂ) * τ + r 1) / 2)) *
      τ.periodPair.weierstrassSigma ((r 0 : ℂ) * τ + r 1) := by
  have h6 : cexp (2 * π * I * τ / 24) ^ 2 = cexp (π * I * τ / 6) := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [eta_eq_exp_mul_tprod, mul_pow, h6]
  rw [siegelFunction_eq_qTheta, UpperHalfPlane.weierstrassSigma_periodPair_eq_qTheta,
    UpperHalfPlane.quasiPeriod_ω₁_periodPair, bernoulliFun_two]
  set e := τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩
  have hE := TauCeti.tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  -- the exponents agree by Legendre's relation, already used to rewrite `η(τ)`
  have key : cexp (π * I * ((r 0 ^ 2 - r 0 + 6⁻¹ : ℝ) : ℂ) * τ) * cexp (π * I * r 1 * (r 0 - 1)) =
      cexp (π * I * τ / 6) * cexp (-((r 0 * (τ * e - 2 * π * I) + r 1 * e) *
        (r 0 * τ + r 1) / 2)) * cexp (e * (r 0 * τ + r 1) ^ 2 / 2 - π * I * (r 0 * τ + r 1)) := by
    simp only [← exp_add]
    congr 1
    push_cast
    ring
  have hk (c d x : ℂ) : 2 * π * I * (c * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) * d *
      (x / (-(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2)) =
        -(c * d * x) := by
    field_simp
  rw [hk]
  linear_combination (-TauCeti.qTheta (cexp (2 * π * I * τ))
    (cexp (2 * π * I * (r 0 * τ + r 1)))) * key

end TauCeti.ModularForm
