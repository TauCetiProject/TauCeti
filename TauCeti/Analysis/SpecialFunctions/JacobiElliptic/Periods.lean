/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Periods of the Jacobian elliptic functions of a complex variable

With `K = K(τ) = (π/2) θ₃²(0|τ)` and `iK′ = τK`, a translation of `u` by a point
`2mK + 2niK′` of the period lattice is a translation of the theta argument `ζ = u/θ₃²(0|τ)` by
`(m + nτ)π`. The four Neville thetas are therefore quasi-periodic with the common multiplier
`q^{-n²} e^{-2inζ}` (`q^{-n²} = e^{-iπτn²}`) and the signs `(-1)^{m+n}`, `(-1)^m`, `1`, `(-1)^n`
of `θ₁, …, θ₄` (DLMF 20.2.6–20.2.9). The multiplier cancels in each quotient, so for all
integers `m`, `n` and every `u` (also at the poles, where both sides are the junk value `0`)

  `sn(u + 2mK + 2niK′) = (-1)^m sn u`, `cn(u + 2mK + 2niK′) = (-1)^{m+n} cn u`,
  `dn(u + 2mK + 2niK′) = (-1)^n dn u`.

In particular `sn(u + 2K) = -sn u`, `sn(u + 2iK′) = sn u`, `cn(u + 2K) = -cn u`,
`cn(u + 2iK′) = -cn u`, `dn(u + 2K) = dn u` and `dn(u + 2iK′) = -dn u` (DLMF Table 22.4.3), and
`sn` has the periods `4K` and `2iK′`, `cn` the periods `4K` and `2K + 2iK′`, and `dn` the periods
`2K` and `4iK′` (DLMF Table 22.4.1). For `τ.im ≤ 0` all these functions are the junk value `0`,
and every statement holds trivially.

## Main results

* `TauCeti.nevilleTheta_s_add_lattice`, `TauCeti.nevilleTheta_c_add_lattice`,
  `TauCeti.nevilleTheta_d_add_lattice`, `TauCeti.nevilleTheta_n_add_lattice`: the
  quasi-periodicity of the Neville thetas on the lattice `2Kℤ + 2iK′ℤ`.
* `TauCeti.jacobiSnTau_add_lattice`, `TauCeti.jacobiCnTau_add_lattice`,
  `TauCeti.jacobiDnTau_add_lattice`: the lattice translations of `sn`, `cn`, `dn`.
* `TauCeti.jacobiSnTau_add_two_mul_jacobiK`: the translations by `2K` and `2iK′`.
* `TauCeti.jacobiSnTau_periodic`, `TauCeti.jacobiCnTau_periodic`, `TauCeti.jacobiDnTau_periodic`:
  the two periods of each function.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.2.4)–(2.2.6), p. 27,
  and (2.2.11)–(2.2.13), p. 28.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §22.35, pp. 504–505.
* NIST *Digital Library of Mathematical Functions*, 20.2.6–20.2.9 and Tables 22.4.1, 22.4.3.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The Neville thetas on the period lattice -/

/-- A lattice point `2mK + 2niK′` in the variable `u` is the lattice point `(m + nτ)π` in the
theta argument `ζ = u/θ₃²(0|τ)`. -/
private theorem add_lattice_div_jacobiThetaThree_sq {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) (m n : ℤ) :
    (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) / jacobiThetaThree 0 τ ^ 2 =
      u / jacobiThetaThree 0 τ ^ 2 + (m + n * τ) * π := by
  have := jacobiThetaThree_zero_ne_zero hτ
  rw [jacobiK_def]
  field_simp

/-- Quasi-periodicity of `θ_s` on the period lattice: with `ζ = u/θ₃²(0|τ)`,
`θ_s(u + 2mK + 2niK′|τ) = (-1)^{m+n} e^{-iπτn²} e^{-2inζ} θ_s(u|τ)`, for every `τ`. -/
theorem nevilleTheta_s_add_lattice (τ u : ℂ) (m n : ℤ) :
    nevilleTheta .s τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) *
        cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2))) * nevilleTheta .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  rw [nevilleTheta_s, nevilleTheta_s, add_lattice_div_jacobiThetaThree_sq hτ,
    jacobiThetaOne_add_lattice]
  ring

/-- Quasi-periodicity of `θ_c` on the period lattice: with `ζ = u/θ₃²(0|τ)`,
`θ_c(u + 2mK + 2niK′|τ) = (-1)^m e^{-iπτn²} e^{-2inζ} θ_c(u|τ)`, for every `τ`. -/
theorem nevilleTheta_c_add_lattice (τ u : ℂ) (m n : ℤ) :
    nevilleTheta .c τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ m * cexp (-(π * I * τ * n ^ 2)) *
        cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2))) * nevilleTheta .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  rw [nevilleTheta_c, nevilleTheta_c, add_lattice_div_jacobiThetaThree_sq hτ,
    jacobiThetaTwo_add_lattice]
  ring

/-- Quasi-periodicity of `θ_d` on the period lattice: with `ζ = u/θ₃²(0|τ)`,
`θ_d(u + 2mK + 2niK′|τ) = e^{-iπτn²} e^{-2inζ} θ_d(u|τ)`, for every `τ`. -/
theorem nevilleTheta_d_add_lattice (τ u : ℂ) (m n : ℤ) :
    nevilleTheta .d τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      cexp (-(π * I * τ * n ^ 2)) *
        cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2))) * nevilleTheta .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  rw [nevilleTheta_d, nevilleTheta_d, add_lattice_div_jacobiThetaThree_sq hτ,
    jacobiThetaThree_add_lattice]
  ring

/-- Quasi-periodicity of `θ_n` on the period lattice: with `ζ = u/θ₃²(0|τ)`,
`θ_n(u + 2mK + 2niK′|τ) = (-1)^n e^{-iπτn²} e^{-2inζ} θ_n(u|τ)`, for every `τ`. -/
theorem nevilleTheta_n_add_lattice (τ u : ℂ) (m n : ℤ) :
    nevilleTheta .n τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ n * cexp (-(π * I * τ * n ^ 2)) *
        cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2))) * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  rw [nevilleTheta_n, nevilleTheta_n, add_lattice_div_jacobiThetaThree_sq hτ,
    jacobiThetaFour_add_lattice]
  ring

/-! ### The lattice translations of `sn`, `cn`, `dn` -/

/-- If `θ_p` and `θ_q` pick up the factors `σ` and `ρ` times the common multiplier
`e^{-iπτn²} e^{-2inζ}` under the lattice translation by `2mK + 2niK′`, then `pq` picks up
`σ/ρ`. -/
private theorem jacobiGlaisherTau_add_lattice_of {p q : JacobiLetter} {τ u σ ρ : ℂ} {m n : ℤ}
    (hp : nevilleTheta p τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      σ * (cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2)))) *
        nevilleTheta p τ u)
    (hq : nevilleTheta q τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      ρ * (cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2)))) *
        nevilleTheta q τ u) :
    jacobiGlaisherTau p q τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      σ / ρ * jacobiGlaisherTau p q τ u := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, hp, hq, mul_right_comm σ, mul_right_comm ρ,
    mul_div_mul_right _ _ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)), mul_div_mul_comm]

/-- **Lattice translations of `sn`**: `sn(u + 2mK + 2niK′) = (-1)^m sn u` for all integers
`m`, `n`, every `u` and every `τ`. -/
theorem jacobiSnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiSnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ m * jacobiSnTau τ u := by
  refine (jacobiGlaisherTau_add_lattice_of (σ := (-1) ^ (m + n)) (ρ := (-1) ^ n)
    (by rw [nevilleTheta_s_add_lattice]; ring) (by rw [nevilleTheta_n_add_lattice]; ring)).trans ?_
  rw [zpow_add₀ (by norm_num), mul_div_cancel_right₀ _ (zpow_ne_zero _ (by norm_num))]

/-- **Lattice translations of `cn`**: `cn(u + 2mK + 2niK′) = (-1)^{m+n} cn u` for all integers
`m`, `n`, every `u` and every `τ`. -/
theorem jacobiCnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiCnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ (m + n) * jacobiCnTau τ u := by
  refine (jacobiGlaisherTau_add_lattice_of (σ := (-1) ^ m) (ρ := (-1) ^ n)
    (by rw [nevilleTheta_c_add_lattice]; ring) (by rw [nevilleTheta_n_add_lattice]; ring)).trans ?_
  rw [div_eq_mul_inv, ← inv_zpow, inv_neg_one, ← zpow_add₀ (by norm_num)]

/-- **Lattice translations of `dn`**: `dn(u + 2mK + 2niK′) = (-1)^n dn u` for all integers
`m`, `n`, every `u` and every `τ`. -/
theorem jacobiDnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiDnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ n * jacobiDnTau τ u := by
  refine (jacobiGlaisherTau_add_lattice_of (σ := 1) (ρ := (-1) ^ n)
    (by rw [nevilleTheta_d_add_lattice]; ring) (by rw [nevilleTheta_n_add_lattice]; ring)).trans ?_
  rw [one_div, ← inv_zpow, inv_neg_one]

/-! ### Translation by `2K` and `2iK′`, and the periods -/

/-- **Translation by the half periods `2K` and `2iK′`** (DLMF Table 22.4.3), with `iK′ = τK`:
`sn(u + 2K) = -sn u`, `sn(u + 2iK′) = sn u`, `cn(u + 2K) = -cn u`, `cn(u + 2iK′) = -cn u`,
`dn(u + 2K) = dn u` and `dn(u + 2iK′) = -dn u`, for every `u` and every `τ`. -/
theorem jacobiSnTau_add_two_mul_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + 2 * jacobiK τ) = -jacobiSnTau τ u ∧
      jacobiSnTau τ (u + 2 * τ * jacobiK τ) = jacobiSnTau τ u ∧
      jacobiCnTau τ (u + 2 * jacobiK τ) = -jacobiCnTau τ u ∧
      jacobiCnTau τ (u + 2 * τ * jacobiK τ) = -jacobiCnTau τ u ∧
      jacobiDnTau τ (u + 2 * jacobiK τ) = jacobiDnTau τ u ∧
      jacobiDnTau τ (u + 2 * τ * jacobiK τ) = -jacobiDnTau τ u := by
  -- `2K` and `2iK′` are the lattice points with `(m, n) = (1, 0)` and `(0, 1)`
  have hK : u + 2 * jacobiK τ =
      u + (2 * ((1 : ℤ) : ℂ) * jacobiK τ + 2 * ((0 : ℤ) : ℂ) * τ * jacobiK τ) := by
    push_cast
    ring
  have hτK : u + 2 * τ * jacobiK τ =
      u + (2 * ((0 : ℤ) : ℂ) * jacobiK τ + 2 * ((1 : ℤ) : ℂ) * τ * jacobiK τ) := by
    push_cast
    ring
  simp only [hK, hτK, jacobiSnTau_add_lattice, jacobiCnTau_add_lattice, jacobiDnTau_add_lattice]
  norm_num

/-- **The periods of `sn`**: `4K` and `2iK′ = 2τK` are periods of `sn(·|τ)`, for every `τ`. -/
theorem jacobiSnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiSnTau τ) (4 * jacobiK τ) ∧
      Function.Periodic (jacobiSnTau τ) (2 * τ * jacobiK τ) := by
  have h : Function.Antiperiodic (jacobiSnTau τ) (2 * jacobiK τ) :=
    fun u ↦ (jacobiSnTau_add_two_mul_jacobiK τ u).1
  refine ⟨?_, fun u ↦ (jacobiSnTau_add_two_mul_jacobiK τ u).2.1⟩
  rw [show 4 * jacobiK τ = 2 * (2 * jacobiK τ) by ring]
  exact h.periodic_two_mul

/-- **The periods of `cn`**: `4K` and `2K + 2iK′ = 2K + 2τK` are periods of `cn(·|τ)`, for
every `τ`. -/
theorem jacobiCnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiCnTau τ) (4 * jacobiK τ) ∧
      Function.Periodic (jacobiCnTau τ) (2 * jacobiK τ + 2 * τ * jacobiK τ) := by
  have h₁ : Function.Antiperiodic (jacobiCnTau τ) (2 * jacobiK τ) :=
    fun u ↦ (jacobiSnTau_add_two_mul_jacobiK τ u).2.2.1
  have h₂ : Function.Antiperiodic (jacobiCnTau τ) (2 * τ * jacobiK τ) :=
    fun u ↦ (jacobiSnTau_add_two_mul_jacobiK τ u).2.2.2.1
  refine ⟨?_, h₁.add h₂⟩
  rw [show 4 * jacobiK τ = 2 * (2 * jacobiK τ) by ring]
  exact h₁.periodic_two_mul

/-- **The periods of `dn`**: `2K` and `4iK′ = 4τK` are periods of `dn(·|τ)`, for every `τ`. -/
theorem jacobiDnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiDnTau τ) (2 * jacobiK τ) ∧
      Function.Periodic (jacobiDnTau τ) (4 * τ * jacobiK τ) := by
  have h : Function.Antiperiodic (jacobiDnTau τ) (2 * τ * jacobiK τ) :=
    fun u ↦ (jacobiSnTau_add_two_mul_jacobiK τ u).2.2.2.2.2
  refine ⟨fun u ↦ (jacobiSnTau_add_two_mul_jacobiK τ u).2.2.2.2.1, ?_⟩
  rw [show 4 * τ * jacobiK τ = 2 * (2 * τ * jacobiK τ) by ring]
  exact h.periodic_two_mul

end TauCeti
