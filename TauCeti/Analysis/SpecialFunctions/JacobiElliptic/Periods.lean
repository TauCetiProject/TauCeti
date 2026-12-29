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

For `0 < τ.im`, with `K = K(τ) = (π/2) θ₃²(0|τ)` and `iK′ = τK`, a translation of `u` by a point
`2mK + 2niK′` of the theta quasi-period lattice in the `u` coordinate translates the theta
argument `ζ = u/θ₃²(0|τ)` by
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

* `TauCeti.JacobiLetter.latticeExponent`: the sign exponents of the four Neville thetas.
* `TauCeti.nevilleTheta_add_lattice`: quasi-periodicity on the theta quasi-period lattice
  `2Kℤ + 2iK′ℤ` in the `u` coordinate.
* `TauCeti.nevilleTheta_add_lattice_eq_zero_iff`: the zeros of each Neville theta are invariant
  under that lattice.
* `TauCeti.jacobiGlaisherTau_add_lattice`: lattice translations of every Glaisher quotient.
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

/-! ### The Neville thetas on the theta quasi-period lattice -/

/-- For `0 < τ.im`, a lattice point `2mK + 2niK′` in the variable `u` is the lattice point
`(m + nτ)π` in the theta argument `ζ = u/θ₃²(0|τ)`. -/
private theorem add_lattice_div_jacobiThetaThree_sq {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) (m n : ℤ) :
    (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) / jacobiThetaThree 0 τ ^ 2 =
      u / jacobiThetaThree 0 τ ^ 2 + (m + n * τ) * π := by
  have := jacobiThetaThree_zero_ne_zero hτ
  rw [jacobiK_def]
  field_simp

/-- The exponent of the sign acquired by `θ_p` under translation by `2mK + 2niK′`:
`m + n`, `m`, `0`, or `n` for the letters `s`, `c`, `d`, or `n`, respectively. -/
def JacobiLetter.latticeExponent : JacobiLetter → ℤ → ℤ → ℤ
  | .s, a, b => a + b
  | .c, a, _ => a
  | .d, _, _ => 0
  | .n, _, b => b

/-- The lattice sign exponent for `θ_s`. -/
@[simp]
theorem JacobiLetter.latticeExponent_s (m n : ℤ) : latticeExponent .s m n = m + n := (rfl)

/-- The lattice sign exponent for `θ_c`. -/
@[simp]
theorem JacobiLetter.latticeExponent_c (m n : ℤ) : latticeExponent .c m n = m := (rfl)

/-- The lattice sign exponent for `θ_d`. -/
@[simp]
theorem JacobiLetter.latticeExponent_d (m n : ℤ) : latticeExponent .d m n = 0 := (rfl)

/-- The lattice sign exponent for `θ_n`. -/
@[simp]
theorem JacobiLetter.latticeExponent_n (m n : ℤ) : latticeExponent .n m n = n := (rfl)

/-- Quasi-periodicity of every Neville theta on the theta quasi-period lattice in the `u`
coordinate. The common exponential multiplier is nonzero, and the sign is determined by the
letter's lattice exponent. The identity holds for every `τ`, including the zero-value domain. -/
theorem nevilleTheta_add_lattice (p : JacobiLetter) (τ u : ℂ) (m n : ℤ) :
    nevilleTheta p τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ p.latticeExponent m n * cexp (-(π * I * τ * n ^ 2)) *
        cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2))) * nevilleTheta p τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  cases p
  · simp only [JacobiLetter.latticeExponent_s, nevilleTheta_s,
      add_lattice_div_jacobiThetaThree_sq hτ, jacobiThetaOne_add_lattice]
    ring
  · simp only [JacobiLetter.latticeExponent_c, nevilleTheta_c,
      add_lattice_div_jacobiThetaThree_sq hτ, jacobiThetaTwo_add_lattice]
    ring
  · simp only [JacobiLetter.latticeExponent_d, zpow_zero, one_mul, nevilleTheta_d,
      add_lattice_div_jacobiThetaThree_sq hτ, jacobiThetaThree_add_lattice]
    ring
  · simp only [JacobiLetter.latticeExponent_n, nevilleTheta_n,
      add_lattice_div_jacobiThetaThree_sq hτ, jacobiThetaFour_add_lattice]
    ring

/-- The zeros of every Neville theta are invariant under the theta quasi-period lattice
`2Kℤ + 2iK′ℤ`: `θ_p(u + 2mK + 2nτK) = 0` exactly when `θ_p(u) = 0`, for every `τ`. -/
theorem nevilleTheta_add_lattice_eq_zero_iff (p : JacobiLetter) (τ u : ℂ) (m n : ℤ) :
    nevilleTheta p τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) = 0 ↔
      nevilleTheta p τ u = 0 := by
  rw [nevilleTheta_add_lattice, mul_eq_zero, or_iff_right]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (exp_ne_zero _)) (exp_ne_zero _)

/-! ### The lattice translations of `sn`, `cn`, `dn` -/

/-- Lattice translations of every Glaisher quotient: the common nonzero exponential
multiplier cancels, leaving the difference of the two lattice sign exponents. The identity
holds at denominator zeros and for every `τ`. -/
theorem jacobiGlaisherTau_add_lattice (p q : JacobiLetter) (τ u : ℂ) (m n : ℤ) :
    jacobiGlaisherTau p q τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ (p.latticeExponent m n - q.latticeExponent m n) *
        jacobiGlaisherTau p q τ u := by
  let E := cexp (-(π * I * τ * n ^ 2)) *
    cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2)))
  simp only [jacobiGlaisherTau_def, nevilleTheta_add_lattice]
  calc
    _ = ((-1) ^ p.latticeExponent m n * nevilleTheta p τ u) * E /
        (((-1) ^ q.latticeExponent m n * nevilleTheta q τ u) * E) := by
      dsimp [E]
      congr 1 <;> ac_rfl
    _ = ((-1) ^ p.latticeExponent m n * nevilleTheta p τ u) /
        ((-1) ^ q.latticeExponent m n * nevilleTheta q τ u) :=
      mul_div_mul_right _ _ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
    _ = _ := by rw [mul_div_mul_comm, zpow_sub₀ (by norm_num)]

/-- **Lattice translations of `sn`**: `sn(u + 2mK + 2niK′) = (-1)^m sn u` for all integers
`m`, `n`, every `u` and every `τ`. -/
theorem jacobiSnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiSnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ m * jacobiSnTau τ u := by
  simpa only [JacobiLetter.latticeExponent_s, JacobiLetter.latticeExponent_n,
    add_sub_cancel_right] using jacobiGlaisherTau_add_lattice .s .n τ u m n

/-- **Lattice translations of `cn`**: `cn(u + 2mK + 2niK′) = (-1)^{m+n} cn u` for all integers
`m`, `n`, every `u` and every `τ`. -/
theorem jacobiCnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiCnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ (m + n) * jacobiCnTau τ u := by
  simpa [sub_eq_add_neg, zpow_add₀, ← inv_zpow] using
    jacobiGlaisherTau_add_lattice .c .n τ u m n

/-- **Lattice translations of `dn`**: `dn(u + 2mK + 2niK′) = (-1)^n dn u` for all integers
`m`, `n`, every `u` and every `τ`. -/
theorem jacobiDnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiDnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ n * jacobiDnTau τ u := by
  simpa [← inv_zpow] using jacobiGlaisherTau_add_lattice .d .n τ u m n

/-! ### Translation by `2K` and `2iK′`, and the periods -/

/-- `sn(·|τ)` changes sign under translation by `2K`, for every `τ`. -/
theorem jacobiSnTau_antiperiodic_two_mul_jacobiK (τ : ℂ) :
    Function.Antiperiodic (jacobiSnTau τ) (2 * jacobiK τ) := by
  intro u
  simpa using jacobiSnTau_add_lattice τ u 1 0

/-- `2iK′ = 2τK` is a period of `sn(·|τ)`, for every `τ`. -/
theorem jacobiSnTau_periodic_two_mul_tau_mul_jacobiK (τ : ℂ) :
    Function.Periodic (jacobiSnTau τ) (2 * τ * jacobiK τ) := by
  intro u
  simpa using jacobiSnTau_add_lattice τ u 0 1

/-- `cn(·|τ)` changes sign under translation by `2K`, for every `τ`. -/
theorem jacobiCnTau_antiperiodic_two_mul_jacobiK (τ : ℂ) :
    Function.Antiperiodic (jacobiCnTau τ) (2 * jacobiK τ) := by
  intro u
  simpa using jacobiCnTau_add_lattice τ u 1 0

/-- `cn(·|τ)` changes sign under translation by `2iK′ = 2τK`, for every `τ`. -/
theorem jacobiCnTau_antiperiodic_two_mul_tau_mul_jacobiK (τ : ℂ) :
    Function.Antiperiodic (jacobiCnTau τ) (2 * τ * jacobiK τ) := by
  intro u
  simpa using jacobiCnTau_add_lattice τ u 0 1

/-- `2K` is a period of `dn(·|τ)`, for every `τ`. -/
theorem jacobiDnTau_periodic_two_mul_jacobiK (τ : ℂ) :
    Function.Periodic (jacobiDnTau τ) (2 * jacobiK τ) := by
  intro u
  simpa using jacobiDnTau_add_lattice τ u 1 0

/-- `dn(·|τ)` changes sign under translation by `2iK′ = 2τK`, for every `τ`. -/
theorem jacobiDnTau_antiperiodic_two_mul_tau_mul_jacobiK (τ : ℂ) :
    Function.Antiperiodic (jacobiDnTau τ) (2 * τ * jacobiK τ) := by
  intro u
  simpa using jacobiDnTau_add_lattice τ u 0 1

/-- **Translations by `2K` and `2iK′`** (DLMF Table 22.4.3), with `iK′ = τK`:
`sn(u + 2K) = -sn u`, `sn(u + 2iK′) = sn u`, `cn(u + 2K) = -cn u`, `cn(u + 2iK′) = -cn u`,
`dn(u + 2K) = dn u` and `dn(u + 2iK′) = -dn u`, for every `u` and every `τ`. -/
@[simp]
theorem jacobiSnTau_add_two_mul_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + 2 * jacobiK τ) = -jacobiSnTau τ u ∧
      jacobiSnTau τ (u + 2 * τ * jacobiK τ) = jacobiSnTau τ u ∧
      jacobiCnTau τ (u + 2 * jacobiK τ) = -jacobiCnTau τ u ∧
      jacobiCnTau τ (u + 2 * τ * jacobiK τ) = -jacobiCnTau τ u ∧
      jacobiDnTau τ (u + 2 * jacobiK τ) = jacobiDnTau τ u ∧
      jacobiDnTau τ (u + 2 * τ * jacobiK τ) = -jacobiDnTau τ u := by
  exact ⟨jacobiSnTau_antiperiodic_two_mul_jacobiK τ u,
    jacobiSnTau_periodic_two_mul_tau_mul_jacobiK τ u,
    jacobiCnTau_antiperiodic_two_mul_jacobiK τ u,
    jacobiCnTau_antiperiodic_two_mul_tau_mul_jacobiK τ u,
    jacobiDnTau_periodic_two_mul_jacobiK τ u,
    jacobiDnTau_antiperiodic_two_mul_tau_mul_jacobiK τ u⟩

/-- **The periods of `sn`**: `4K` and `2iK′ = 2τK` are periods of `sn(·|τ)`, for every `τ`. -/
theorem jacobiSnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiSnTau τ) (4 * jacobiK τ) ∧
      Function.Periodic (jacobiSnTau τ) (2 * τ * jacobiK τ) := by
  refine ⟨?_, jacobiSnTau_periodic_two_mul_tau_mul_jacobiK τ⟩
  convert (jacobiSnTau_antiperiodic_two_mul_jacobiK τ).periodic_two_mul using 1
  ring

/-- **The periods of `cn`**: `4K` and `2K + 2iK′ = 2K + 2τK` are periods of `cn(·|τ)`, for
every `τ`. -/
theorem jacobiCnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiCnTau τ) (4 * jacobiK τ) ∧
      Function.Periodic (jacobiCnTau τ) (2 * jacobiK τ + 2 * τ * jacobiK τ) := by
  refine ⟨?_, (jacobiCnTau_antiperiodic_two_mul_jacobiK τ).add
    (jacobiCnTau_antiperiodic_two_mul_tau_mul_jacobiK τ)⟩
  convert (jacobiCnTau_antiperiodic_two_mul_jacobiK τ).periodic_two_mul using 1
  ring

/-- **The periods of `dn`**: `2K` and `4iK′ = 4τK` are periods of `dn(·|τ)`, for every `τ`. -/
theorem jacobiDnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiDnTau τ) (2 * jacobiK τ) ∧
      Function.Periodic (jacobiDnTau τ) (4 * τ * jacobiK τ) := by
  refine ⟨jacobiDnTau_periodic_two_mul_jacobiK τ, ?_⟩
  convert (jacobiDnTau_antiperiodic_two_mul_tau_mul_jacobiK τ).periodic_two_mul using 1
  ring

end TauCeti
