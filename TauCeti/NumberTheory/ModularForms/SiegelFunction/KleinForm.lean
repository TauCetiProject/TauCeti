/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Sigma
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.KleinForm
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm

/-!
# Siegel functions as Klein forms, and their values at CM lattices

For `r = (r₁, r₂) ∈ ℝ²` and `τ` in the upper half-plane, the Siegel function `g_r(τ)` is the Klein
form `𝔨(u; L)` of the lattice `L = ℤ τ + ℤ` at `u = r₁ τ + r₂` (`PeriodPair.kleinForm`), up to the
factor `2π i η_D(τ)²`, where `η_D` is the Dedekind eta function:

  `g_r(τ) = 2π i η_D(τ)² 𝔨(r₁ τ + r₂; ℤ τ + ℤ)`.

Since `(2π i)¹² η_D(τ)²⁴ = (2π)¹² Δ(τ)` is the discriminant `g₂³ - 27 g₃²` of `ℤ τ + ℤ`, and the
Klein form and the discriminant are homogeneous of degrees `1` and `-12` in the lattice, the twelfth
power of a Siegel value is the twelfth power of a Klein-form value times the discriminant of any
lattice `c (ℤ τ + ℤ)`, `c ∈ ℂˣ`:

  `g_r(τ)¹² = 𝔨(c (r₁ τ + r₂); c (ℤ τ + ℤ))¹² Δ(c (ℤ τ + ℤ))`.

Recall that the Klein form at `u` is the torsion value `σ[u]` of the reduced sigma function
(`PeriodPair.kleinForm_eq_torsionValue_reducedSigma`). For a normalised pointed lattice
`(Λ, t, a₁)` (`PeriodPair.IsNormalizedPointed`) with `Λ = c (ℤ τ + ℤ)` and
`t = c (r°₁ τ + r°₂)` this gives `a₁⁴ - 64 = g_{r°}(τ)¹²`. If `(Λ, t, a₁)` is a CM lattice for a
squarefree `d ≡ 7 mod 8`, then `Δ(Λ) = a₁⁴ - 64` is a unit at every prime: `‖ι Δ(Λ)‖ = 1` for
every ring homomorphism `ι` from `ℂ` into an ultrametric seminormed ring with multiplicative norm
and `‖1‖ = 1` (`PeriodPair.IsCMLattice.norm_map_weierstrassCurve_Δ_eq_one`). Hence, for every
ring homomorphism `ι` from `ℂ` into an ultrametric seminormed ring with multiplicative norm (such as
`ℂ_[p]`; here `‖1‖ = 1` is not needed, as for `‖1‖ = 0` every norm vanishes) and for
`u = c (r₁ τ + r₂)`, the torsion values `σ[u]` of the reduced sigma function and
`θ[u]` of the translated theta function `θ = Λ.translatedTheta t` satisfy
`‖ι σ[u]‖ = ‖ι g_r(τ)‖`
(`PeriodPair.IsCMLattice.norm_map_torsionValue_reducedSigma_eq_norm_map_siegelFunction`), and
`‖ι θ[u]‖ = ‖ι g_{r + r°}(τ)‖` when `u` is a torsion point
(`PeriodPair.IsCMLattice.norm_map_torsionValue_translatedTheta_eq_norm_map_siegelFunction`).

## Main results

* `TauCeti.ModularForm.siegelFunction_eq_kleinForm`: `g_r(τ) = 2π i η_D(τ)² 𝔨(r₁ τ + r₂; ℤ τ + ℤ)`.
* `TauCeti.ModularForm.siegelFunction_pow_twelve_eq_kleinForm_pow_twelve_mul_Δ`:
  `g_r(τ)¹² = 𝔨(u; L)¹² Δ(L)` for `L = c (ℤ τ + ℤ)` and `u = c (r₁ τ + r₂)`.
* `TauCeti.ModularForm.norm_map_kleinForm_eq_norm_map_siegelFunction`: if `‖ι Δ(L)‖ = 1`, then
  `‖ι 𝔨(u; L)‖ = ‖ι g_r(τ)‖`.
* `PeriodPair.IsNormalizedPointed.pow_four_sub_sixty_four_eq_siegelFunction_pow_twelve`:
  `a₁⁴ - 64 = g_{r°}(τ)¹²` for a normalised pointed lattice `(c (ℤ τ + ℤ), c (r°₁ τ + r°₂), a₁)`.
* `PeriodPair.IsCMLattice.norm_map_torsionValue_reducedSigma_eq_norm_map_siegelFunction` and
  `PeriodPair.IsCMLattice.norm_map_torsionValue_translatedTheta_eq_norm_map_siegelFunction`:
  for a CM lattice with squarefree `d ≡ 7 mod 8` and `ι` into an ultrametric seminormed ring with
  multiplicative norm, `‖ι σ[u]‖ = ‖ι g_r(τ)‖` and, at torsion points,
  `‖ι θ[u]‖ = ‖ι g_{r + r°}(τ)‖`.

## References

* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Springer, 1981.
-/

public section

open Complex
open scoped Real UpperHalfPlane ModularForm

namespace TauCeti.ModularForm

/-- **The Siegel function as a Klein form.** For `r = (r₁, r₂) ∈ ℝ²` and `τ` in the upper
half-plane, `g_r(τ) = 2π i η_D(τ)² 𝔨(r₁ τ + r₂; ℤ τ + ℤ)`, where `η_D` is the Dedekind eta function
and `𝔨` the Klein form (`PeriodPair.kleinForm`). -/
theorem siegelFunction_eq_kleinForm (r : Fin 2 → ℝ) (τ : ℍ) :
    siegelFunction r τ = 2 * π * I * η τ ^ 2 * τ.periodPair.kleinForm (r 0 * τ + r 1) := by
  -- `η_ℝ(r₁ τ + r₂) = r₁ η(τ) + r₂ η(1)`, as `η_ℝ` is `ℝ`-linear and extends `η`
  have hη : τ.periodPair.quasiPeriodExtension (r 0 * τ + r 1) =
      r 0 * τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₁_mem_lattice⟩ +
        r 1 * τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩ := by
    rw [← PeriodPair.quasiPeriodExtension_coe, ← PeriodPair.quasiPeriodExtension_coe]
    simp only [PeriodPair.quasiPeriodExtension_apply, map_add, map_mul, conj_ofReal, map_one,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    ring
  rw [siegelFunction_eq_weierstrassSigma, PeriodPair.kleinForm_def, hη]
  ring

/-- **The twelfth power of a Siegel value.** For `r = (r₁, r₂) ∈ ℝ²`, `τ` in the upper half-plane
and `c ∈ ℂˣ`, let `L = c (ℤ τ + ℤ)` and `u = c (r₁ τ + r₂)`. Then `g_r(τ)¹² = 𝔨(u; L)¹² Δ(L)`, where
`Δ(L) = g₂³ - 27 g₃²` is the discriminant of `L`. -/
theorem siegelFunction_pow_twelve_eq_kleinForm_pow_twelve_mul_Δ (r : Fin 2 → ℝ) (τ : ℍ)
    (c : ℂˣ) :
    siegelFunction r τ ^ 12 =
      (c • τ.periodPair).kleinForm (c * (r 0 * τ + r 1)) ^ 12 *
        (c • τ.periodPair).weierstrassCurve.Δ := by
  rw [PeriodPair.kleinForm_smul, PeriodPair.weierstrassCurve_smul,
    WeierstrassCurve.variableChange_Δ, UpperHalfPlane.weierstrassCurve_Δ_periodPair,
    siegelFunction_eq_kleinForm]
  -- `(2π i)¹² η_D(τ)²⁴ = (2π)¹² Δ(τ)` and `c¹² c⁻¹² = 1`
  have hc : (c : ℂ) ^ 12 * (c : ℂ)⁻¹ ^ 12 = 1 := by simp
  have hI : I ^ 12 = 1 := by
    rw [I_pow_eq_pow_mod]
    norm_num
  simp only [_root_.ModularForm.discriminant, Units.val_inv_eq_inv_val]
  linear_combination (2 * π) ^ 12 * η τ ^ 24 * τ.periodPair.kleinForm (r 0 * τ + r 1) ^ 12 *
    (hI - hc)

variable {R : Type*} [SeminormedRing R] [NormMulClass R]

/-- **Absolute values of Klein forms and Siegel values.** Let `L = c (ℤ τ + ℤ)` with `c ∈ ℂˣ`,
`u = c (r₁ τ + r₂)` with `r ∈ ℝ²`, and `ι` a ring homomorphism from `ℂ` into a seminormed ring with
multiplicative norm. If `‖ι Δ(L)‖ = 1`, then `‖ι 𝔨(u; L)‖ = ‖ι g_r(τ)‖`. -/
theorem norm_map_kleinForm_eq_norm_map_siegelFunction (ι : ℂ →+* R) (r : Fin 2 → ℝ) (τ : ℍ)
    (c : ℂˣ) (hΔ : ‖ι (c • τ.periodPair).weierstrassCurve.Δ‖ = 1) :
    ‖ι ((c • τ.periodPair).kleinForm (c * (r 0 * τ + r 1)))‖ = ‖ι (siegelFunction r τ)‖ := by
  -- `‖ι Δ‖ = ‖ι Δ‖ ‖1‖` gives `‖1‖ = 1`
  have h1 := norm_mul (ι (c • τ.periodPair).weierstrassCurve.Δ) 1
  rw [mul_one, hΔ, one_mul] at h1
  have : NormOneClass R := ⟨h1.symm⟩
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 12 ≠ 0)).mp ?_
  rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow,
    siegelFunction_pow_twelve_eq_kleinForm_pow_twelve_mul_Δ r τ c, map_mul, norm_mul, hΔ, mul_one]

end TauCeti.ModularForm

namespace PeriodPair

open TauCeti TauCeti.ModularForm

variable {d : ℕ} {τ : ℍ} {c : ℂˣ} {t a₁ : ℂ}

/-- **The discriminant of a normalised pointed lattice as a Siegel value.** If
`(c (ℤ τ + ℤ), c (r°₁ τ + r°₂), a₁)` is a normalised pointed lattice, then
`a₁⁴ - 64 = g_{r°}(τ)¹²`. -/
theorem IsNormalizedPointed.pow_four_sub_sixty_four_eq_siegelFunction_pow_twelve
    {r : Fin 2 → ℝ} (h : (c • τ.periodPair).IsNormalizedPointed (c * (r 0 * τ + r 1)) a₁) :
    a₁ ^ 4 - 64 = siegelFunction r τ ^ 12 := by
  rw [← h.scaledDiscr_eq, scaledDiscr_eq_kleinForm_pow_twelve_mul_Δ h.notMem h.two_mul_mem,
    siegelFunction_pow_twelve_eq_kleinForm_pow_twelve_mul_Δ r τ c]

variable {R : Type*} [SeminormedRing R] [NormMulClass R] [IsUltrametricDist R]

/-- **Absolute values of torsion values of `σ` at a CM lattice through Siegel values.** Let
`d ≡ 7 mod 8` be squarefree, `(c (ℤ τ + ℤ), t, a₁)` a CM lattice, `σ` its reduced sigma function,
and `ι` a ring homomorphism from `ℂ` into an ultrametric seminormed ring with multiplicative norm
(such as `ℂ_[p]`). For `r ∈ ℝ²` and `u = c (r₁ τ + r₂)`, `‖ι σ[u]‖ = ‖ι g_r(τ)‖`. -/
theorem IsCMLattice.norm_map_torsionValue_reducedSigma_eq_norm_map_siegelFunction
    (hd : d % 8 = 7) (hsq : Squarefree d) (h : (c • τ.periodPair).IsCMLattice d t a₁)
    (ι : ℂ →+* R) (r : Fin 2 → ℝ) :
    ‖ι ((ZLattice.sigmaSignData (c • τ.periodPair).lattice).torsionValue
        (c • τ.periodPair).reducedSigma (c * (r 0 * τ + r 1)))‖ = ‖ι (siegelFunction r τ)‖ := by
  -- if `‖1‖ = 0`, every norm vanishes; otherwise `‖1‖ = 1`
  refine norm_eq_norm_of_normOneClass fun _ ↦ ?_
  rw [← kleinForm_eq_torsionValue_reducedSigma]
  exact norm_map_kleinForm_eq_norm_map_siegelFunction ι r τ c
    (h.norm_map_weierstrassCurve_Δ_eq_one hd hsq ι)

/-- **Absolute values of torsion values of `θ` at a CM lattice through Siegel values.** Let
`d ≡ 7 mod 8` be squarefree, `(c (ℤ τ + ℤ), t, a₁)` a CM lattice with `t = c (r°₁ τ + r°₂)`, `θ` its
translated theta function, and `ι` a ring homomorphism from `ℂ` into an ultrametric seminormed ring
with multiplicative norm (such as `ℂ_[p]`). If `u = c (r₁ τ + r₂)` is a torsion point
(`n u ∈ Λ` with `n ≠ 0`, that is, `r ∈ ℚ²`), then `‖ι θ[u]‖ = ‖ι g_{r + r°}(τ)‖`. -/
theorem IsCMLattice.norm_map_torsionValue_translatedTheta_eq_norm_map_siegelFunction
    (hd : d % 8 = 7) (hsq : Squarefree d) {r₀ : Fin 2 → ℝ}
    (h : (c • τ.periodPair).IsCMLattice d (c * (r₀ 0 * τ + r₀ 1)) a₁) (ι : ℂ →+* R)
    {r : Fin 2 → ℝ} {n : ℕ} (hn : n ≠ 0)
    (hnu : (n : ℂ) * (c * (r 0 * τ + r 1)) ∈ (c • τ.periodPair).lattice) :
    ‖ι ((ZLattice.sigmaSignData (c • τ.periodPair).lattice).torsionValue
        ((c • τ.periodPair).translatedTheta (c * (r₀ 0 * τ + r₀ 1))) (c * (r 0 * τ + r 1)))‖ =
      ‖ι (siegelFunction (r + r₀) τ)‖ := by
  -- if `‖1‖ = 0`, every norm vanishes; otherwise `‖1‖ = 1`
  refine norm_eq_norm_of_normOneClass fun _ ↦ ?_
  have hut : (c : ℂ) * (r 0 * τ + r 1) + c * (r₀ 0 * τ + r₀ 1) =
      c * ((r + r₀) 0 * τ + (r + r₀) 1) := by
    simp only [Pi.add_apply, ofReal_add]
    ring
  rw [h.isNormalizedPointed.norm_map_torsionValue_translatedTheta ι hn hnu, hut]
  exact norm_map_kleinForm_eq_norm_map_siegelFunction ι (r + r₀) τ c
    (h.norm_map_weierstrassCurve_Δ_eq_one hd hsq ι)

end PeriodPair
