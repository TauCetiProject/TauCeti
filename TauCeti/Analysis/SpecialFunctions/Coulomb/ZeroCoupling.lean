/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Hankel
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SecondTransformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Bessel

/-!
# Coulomb waves at zero coupling

Without the Coulomb potential, `η = 0`, the Coulomb wave equation is the radial free equation
`w'' + (1 − ℓ(ℓ + 1)/ρ²) w = 0`, solved by the Riccati–Bessel functions `ρ j_ℓ(ρ)` and
`ρ y_ℓ(ρ)`. With the normalisations of the Coulomb waves (DLMF 33.5.3),

`F_ℓ(0, ρ) = ρ j_ℓ(ρ)`,   `G_ℓ(0, ρ) = −ρ y_ℓ(ρ)`,   `H^±_ℓ(0, ρ) = ±i ρ h^{(1,2)}_ℓ(ρ)`,

for every real `ρ` (the first even for complex radius). DLMF states the irregular forms for
`ρ > 0`. At `ρ = 0` the irregular identities are only equalities of junk values: the
right-hand sides carry the factor `ρ`, and the Lean definitions of `G_ℓ` and `H^±_ℓ` give the
junk value `0` at the origin, whereas mathematically `G_0(0, ρ) = cos ρ` and
`H^±_0(0, ρ) = e^{±iρ}` tend to `1` and `G_ℓ(0, ρ)` is singular for `ℓ ≥ 1`. Here `h⁽¹⁾_ℓ` and
`h⁽²⁾_ℓ` are the spherical Hankel functions `j_ℓ ± iy_ℓ`. These are the free solutions of
scattering theory (Chadan–Sabatier, Ch. I, (I.1.7)–(I.1.9)), against which the Coulomb waves of
nonzero `η` are compared.

For `F_ℓ`, Kummer's second transformation turns `e^{iz} 𝐌(ℓ + 1, 2ℓ + 2, −2iz)` into the `₀F₁` of
`j_ℓ`, and the normalising constant `C_ℓ(0) = 1/(2ℓ + 1)!!` against `Γ(ℓ + 3/2)` leaves the
factor `√π/2^{ℓ+1}` of `j_ℓ`. For `H^±_ℓ`, Tricomi's function `U(ℓ + 1, 2ℓ + 2, ∓2iρ)` is
`e^{∓iρ}(∓2iρ)^{−ℓ} k_ℓ(∓iρ)/π` (`Complex.kummerU_natCast_add_one_eq_modifiedSphericalBesselK`),
and `k_ℓ(∓iρ)` is a multiple of `h^{(1,2)}_ℓ(ρ)`. The irregular wave `G_ℓ` is the average of the
two.

## Main results

* `TauCeti.coulombFComplex_zero_left`, `TauCeti.coulombF_zero_left`: `F_ℓ(0, z) = z j_ℓ(z)`;
* `TauCeti.coulombHPlus_zero_left`, `TauCeti.coulombHMinus_zero_left`:
  `H^±_ℓ(0, ρ) = ±i ρ h^{(1,2)}_ℓ(ρ)`;
* `TauCeti.coulombG_zero_left`: `G_ℓ(0, ρ) = −ρ y_ℓ(ρ)`.

## References

* NIST Digital Library of Mathematical Functions, [33.5.3](https://dlmf.nist.gov/33.5.E3),
  [13.6.9](https://dlmf.nist.gov/13.6.E9) and [13.6.10](https://dlmf.nist.gov/13.6.E10).
* K. Chadan and P. C. Sabatier, *Inverse Problems in Quantum Scattering Theory*, 2nd ed.,
  Springer, 1989, Ch. I, §1.
-/

public section

noncomputable section

open Complex
open scoped Real Nat

namespace TauCeti

/-- **The regular wave at zero coupling** (DLMF 33.5.3): the entire extension satisfies
`F_ℓ(0, z) = z j_ℓ(z)` for every complex `z`. -/
theorem coulombFComplex_zero_left (ℓ : ℕ) (z : ℂ) :
    coulombFComplex ℓ 0 z = z * sphericalBesselJ ℓ z := by
  have ha : ∀ k : ℕ, (ℓ : ℂ) + 1 + 1 / 2 ≠ -k := fun k hk => by
    have h := congrArg re hk
    simp only [add_re, natCast_re, one_re, div_ofNat_re, neg_re] at h
    linarith [(ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ), (k.cast_nonneg : (0 : ℝ) ≤ k)]
  -- Kummer's second transformation at `a = ℓ + 1`, `x = −iz`
  have hK := exp_neg_mul_kummer_two_mul ha (-(z * I))
  rw [neg_neg, show 2 * ((ℓ : ℂ) + 1) = 2 * ℓ + 2 by ring,
    show 2 * -(z * I) = -2 * z * I by ring,
    show (-(z * I)) ^ 2 / 4 = -(z / 2) ^ 2 by ring_nf; rw [I_sq]; ring,
    show (ℓ : ℂ) + 1 + 1 / 2 = ℓ + 3 / 2 by ring] at hK
  have hΓ₂ : Gamma (2 * (ℓ : ℂ) + 2) = ((2 * ℓ + 1)! : ℂ) := by
    rw [show 2 * (ℓ : ℂ) + 2 = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  have hΓ : Gamma ((ℓ : ℂ) + 3 / 2) = ((2 * ℓ + 1)‼ : ℂ) * √π / 2 ^ (ℓ + 1) := by
    rw [show (ℓ : ℂ) + 3 / 2 = ℓ + 1 + 1 / 2 by ring, Gamma_natCast_add_one_add_half]
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hd : ((2 * ℓ + 1)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  rw [coulombFComplex_def, sphericalBesselJ_def, coulombC_zero_right, ofReal_zero, zero_mul,
    add_zero]
  calc _ = ((((2 * ℓ + 1)‼ : ℝ)⁻¹ : ℝ) : ℂ) * z ^ (ℓ + 1) * ((2 * ℓ + 1)! : ℂ) *
        (cexp (z * I) * regularizedHGFun {(ℓ : ℂ) + 1} {2 * (ℓ : ℂ) + 2} (-2 * z * I)) := by ring
    _ = _ := by
      rw [hK, hΓ₂, hΓ, div_pow z 2 ℓ]
      push_cast
      field_simp
      ring

/-- **The regular wave at zero coupling** (DLMF 33.5.3): `F_ℓ(0, ρ) = ρ j_ℓ(ρ)` for every real
`ρ`. -/
theorem coulombF_zero_left (ℓ : ℕ) (ρ : ℝ) :
    coulombF ℓ 0 ρ = (ρ : ℂ) * sphericalBesselJ ℓ ρ := by
  rw [← coulombFComplex_ofReal, coulombFComplex_zero_left]

/-- The Tricomi factor of `H^±_ℓ(0, ·)`: on the slit plane,
`(2z)^{ℓ+1} U(ℓ + 1, 2ℓ + 2, 2z) = 2z e^z k_ℓ(z)/π`. -/
private theorem cpow_mul_kummerU_eq_modifiedSphericalBesselK (ℓ : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (2 * z) ^ ((ℓ : ℂ) + 1) * kummerU (ℓ + 1) (2 * ℓ + 2) (2 * z) =
      2 * z * cexp z * modifiedSphericalBesselK ℓ z / π := by
  have hne : 2 * z ≠ 0 := mul_ne_zero two_ne_zero (slitPlane_ne_zero hz)
  have hpow : (2 * z) ^ (ℓ + 1) * (2 * z) ^ (-(ℓ : ℤ)) = 2 * z := by
    rw [← zpow_natCast, ← zpow_add₀ hne]
    simp
  rw [kummerU_natCast_add_one_eq_modifiedSphericalBesselK ℓ hz, ← Nat.cast_add_one,
    cpow_natCast]
  linear_combination (cexp z * modifiedSphericalBesselK ℓ z / π) * hpow

/-- **The outgoing wave at zero coupling**: `H⁺_ℓ(0, ρ) = i ρ h⁽¹⁾_ℓ(ρ)`. Without the
logarithmic phase this holds for every real `ρ`; at `ρ = 0` it is an equality of junk values,
both sides being `0` by the conventions of the definitions. -/
theorem coulombHPlus_zero_left (ℓ : ℕ) (ρ : ℝ) :
    coulombHPlus ℓ 0 ρ = I * ρ * sphericalHankelH1 ℓ ρ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp [coulombHPlus_def, Nat.cast_add_one_ne_zero]
  have hz : -(ρ : ℂ) * I ∈ slitPlane := by simp [mem_slitPlane_iff, hρ]
  have hk := modifiedSphericalBesselK_eq_sphericalHankelH1 ℓ (-(ρ : ℂ) * I)
  rw [show I * (-(ρ : ℂ) * I) = ρ by linear_combination -(ρ : ℂ) * I_sq] at hk
  -- the phase `θ_ℓ(0, ρ) = ρ − ℓπ/2` against `e^{−iρ}` leaves `(−i)^ℓ`
  have he : cexp ((coulombTheta ℓ 0 ρ : ℂ) * I) * cexp (-(ρ : ℂ) * I) = (-I) ^ ℓ := by
    rw [← exp_add, ← exp_neg_pi_div_two_mul_I, ← exp_natCast_mul, coulombTheta_zero_left]
    push_cast
    ring_nf
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [coulombHPlus_def, ofReal_zero, zero_mul, add_zero, mul_assoc,
    show -2 * (ρ : ℂ) * I = 2 * (-(ρ : ℂ) * I) by ring,
    cpow_mul_kummerU_eq_modifiedSphericalBesselK ℓ hz, hk]
  calc _ = (cexp ((coulombTheta ℓ 0 ρ : ℂ) * I) * cexp (-(ρ : ℂ) * I)) * I ^ ℓ *
        (I * ρ * sphericalHankelH1 ℓ ρ) := by field_simp
    _ = _ := by rw [he, ← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow, one_mul]

/-- **The incoming wave at zero coupling**: `H⁻_ℓ(0, ρ) = −i ρ h⁽²⁾_ℓ(ρ)`. Without the
logarithmic phase this holds for every real `ρ`; at `ρ = 0` it is an equality of junk values,
both sides being `0` by the conventions of the definitions. -/
theorem coulombHMinus_zero_left (ℓ : ℕ) (ρ : ℝ) :
    coulombHMinus ℓ 0 ρ = -I * ρ * sphericalHankelH2 ℓ ρ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp [coulombHMinus_def, Nat.cast_add_one_ne_zero]
  have hz : (ρ : ℂ) * I ∈ slitPlane := by simp [mem_slitPlane_iff, hρ]
  have hk := modifiedSphericalBesselK_eq_sphericalHankelH2 ℓ ((ρ : ℂ) * I)
  rw [show -(I * ((ρ : ℂ) * I)) = ρ by linear_combination -(ρ : ℂ) * I_sq] at hk
  -- the phase `−θ_ℓ(0, ρ) = ℓπ/2 − ρ` against `e^{iρ}` leaves `i^ℓ`
  have he : cexp (-((coulombTheta ℓ 0 ρ : ℂ) * I)) * cexp ((ρ : ℂ) * I) = I ^ ℓ := by
    conv_rhs => rw [← exp_pi_div_two_mul_I, ← exp_natCast_mul]
    rw [← exp_add, coulombTheta_zero_left]
    push_cast
    ring_nf
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [coulombHMinus_def, ofReal_zero, zero_mul, sub_zero, mul_assoc,
    show 2 * (ρ : ℂ) * I = 2 * ((ρ : ℂ) * I) by ring,
    cpow_mul_kummerU_eq_modifiedSphericalBesselK ℓ hz, hk]
  calc _ = (cexp (-((coulombTheta ℓ 0 ρ : ℂ) * I)) * cexp ((ρ : ℂ) * I)) * (-I) ^ ℓ *
        (-I * ρ * sphericalHankelH2 ℓ ρ) := by field_simp
    _ = _ := by rw [he, ← mul_pow, mul_neg, I_mul_I, neg_neg, one_pow, one_mul]

/-- **The irregular wave at zero coupling** (DLMF 33.5.3): `G_ℓ(0, ρ) = −ρ y_ℓ(ρ)`. DLMF states
it for `ρ > 0`. Without the logarithmic phase the statement holds for every real `ρ`, but at
`ρ = 0` it is an equality of junk values (both sides `0`), not DLMF 33.5.3 at the origin, where
`G_0(0, ρ) = cos ρ` tends to `1`. -/
theorem coulombG_zero_left (ℓ : ℕ) (ρ : ℝ) :
    coulombG ℓ 0 ρ = -(ρ : ℂ) * sphericalBesselY ℓ ρ := by
  rw [coulombG_def, coulombHPlus_zero_left, coulombHMinus_zero_left,
    sphericalHankelH1_def, sphericalHankelH2_def]
  linear_combination (ρ : ℂ) * sphericalBesselY ℓ ρ * I_sq

end TauCeti
