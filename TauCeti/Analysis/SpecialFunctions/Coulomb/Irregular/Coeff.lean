/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Coulomb.RegularSolution

/-!
# The coefficients of the series of the irregular Coulomb function `h(ε, ℓ; r)`

The irregular Coulomb function `h(ε, ℓ; r)` of the variables `(ε, r)` has, for `r ≠ 0`, an
expansion (DLMF 33.19.3) consisting of a finite sum `∑_{k=0}^{2ℓ} (2ℓ - k)! γ_k/k! · (2r)^{k-ℓ}`,
a power series `∑_k δ_k r^{k+ℓ+1}`, and a logarithmic multiple of the regular function
`f(ε, ℓ; r)`. This file defines the three coefficient sequences that enter it, for real `ε` and
`ℓ : ℕ`:

* `γ₀ = γ₁ = 1` and `γ_k = γ_{k-1} - ¼ (k - 1)(k - 2ℓ - 2) ε γ_{k-2}` for `k ≥ 2` (DLMF 33.19.4);
* `β₀ = β₁ = 0` and
  `β_k = β_{k-1} - ¼ (k - 1)(k - 2ℓ - 2) ε β_{k-2} - ½ (k - 1) ε γ_{k-2}` for `k ≥ 2`
  (DLMF 33.19.7);
* `δ₀ = (β_{2ℓ+1} - 2(ψ(2ℓ + 2) + ψ(1)) A) α₀`, `δ₁ = (β_{2ℓ+2} - 2(ψ(2ℓ + 3) + ψ(2)) A) α₁` and
  `k(k + 2ℓ + 1) δ_k + 2δ_{k-1} + ε δ_{k-2} + 2(2k + 2ℓ + 1) A α_k = 0` for `k ≥ 2`
  (DLMF 33.19.5–33.19.6),

where `α_k` are the coefficients of `f` (`TauCeti.coulombEnergyCoeff`), `A = A(ε, ℓ)`
(`TauCeti.coulombEnergyA`) and `ψ` is the digamma function, real at the positive integers. The
sequences are defined for every real `ε` and have no junk values.

## Main declarations

* `TauCeti.coulombEnergyGammaCoeff`: the coefficients `γ_k`, with `γ_k = 1` at `ε = 0`
  (`TauCeti.coulombEnergyGammaCoeff_zero_left`).
* `TauCeti.coulombEnergyBetaCoeff`: the coefficients `β_k`, with `β_k = 0` at `ε = 0`
  (`TauCeti.coulombEnergyBetaCoeff_zero_left`).
* `TauCeti.coulombEnergyDeltaCoeff`: the coefficients `δ_k`, with their recurrence
  (`TauCeti.coulombEnergyDeltaCoeff_recurrence`).

## References

* *NIST Digital Library of Mathematical Functions*, [§33.19](https://dlmf.nist.gov/33.19).

The definitions are adapted from the lean-DLMF project (B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>), `DLMF/Coulomb/Energy/Basic.lean`
(`coulombGammaCoeff`, `coulombBetaCoeff`, `coulombDeltaCoeff` and their evaluation lemmas) and
`DLMF/Coulomb/Energy/Series.lean` (`coulombDeltaCoeff_recurrence`).
-/

public section

noncomputable section

open scoped Nat

namespace TauCeti

/-! ### The coefficients `γ_k` -/

/-- The coefficients `γ_k` of the finite part of the series of the irregular Coulomb function
`h(ε, ℓ; r)` (DLMF 33.19.4): `γ₀ = γ₁ = 1` and `γ_k = γ_{k-1} - ¼ (k - 1)(k - 2ℓ - 2) ε γ_{k-2}`
for `k ≥ 2`. -/
def coulombEnergyGammaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
      coulombEnergyGammaCoeff ε ℓ (k + 1) -
        ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * ε * coulombEnergyGammaCoeff ε ℓ k / 4

/-- `γ₀ = 1`. -/
@[simp]
theorem coulombEnergyGammaCoeff_zero (ε : ℝ) (ℓ : ℕ) : coulombEnergyGammaCoeff ε ℓ 0 = 1 := by
  rw [coulombEnergyGammaCoeff]

/-- `γ₁ = 1`. -/
@[simp]
theorem coulombEnergyGammaCoeff_one (ε : ℝ) (ℓ : ℕ) : coulombEnergyGammaCoeff ε ℓ 1 = 1 := by
  rw [coulombEnergyGammaCoeff]

/-- The recurrence of the `γ_k` (DLMF 33.19.4) at `k + 2`:
`γ_{k+2} = γ_{k+1} - ¼ (k + 1)(k - 2ℓ) ε γ_k`. -/
theorem coulombEnergyGammaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombEnergyGammaCoeff ε ℓ (k + 2) =
      coulombEnergyGammaCoeff ε ℓ (k + 1) -
        ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * ε * coulombEnergyGammaCoeff ε ℓ k / 4 := by
  rw [coulombEnergyGammaCoeff]

/-- At `ε = 0` every `γ_k` is `1`. -/
@[simp]
theorem coulombEnergyGammaCoeff_zero_left (ℓ k : ℕ) : coulombEnergyGammaCoeff 0 ℓ k = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact coulombEnergyGammaCoeff_zero 0 ℓ
    | 1 => exact coulombEnergyGammaCoeff_one 0 ℓ
    | k + 2 => rw [coulombEnergyGammaCoeff_add_two, ih (k + 1) (by omega), mul_zero, zero_mul,
        zero_div, sub_zero]

/-! ### The coefficients `β_k` -/

/-- The auxiliary coefficients `β_k` of the series of the irregular Coulomb function
`h(ε, ℓ; r)` (DLMF 33.19.7): `β₀ = β₁ = 0` and
`β_k = β_{k-1} - ¼ (k - 1)(k - 2ℓ - 2) ε β_{k-2} - ½ (k - 1) ε γ_{k-2}` for `k ≥ 2`. -/
def coulombEnergyBetaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
      coulombEnergyBetaCoeff ε ℓ (k + 1) -
          ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * ε * coulombEnergyBetaCoeff ε ℓ k / 4 -
        ((k : ℝ) + 1) * ε * coulombEnergyGammaCoeff ε ℓ k / 2

/-- `β₀ = 0`. -/
@[simp]
theorem coulombEnergyBetaCoeff_zero (ε : ℝ) (ℓ : ℕ) : coulombEnergyBetaCoeff ε ℓ 0 = 0 := by
  rw [coulombEnergyBetaCoeff]

/-- `β₁ = 0`. -/
@[simp]
theorem coulombEnergyBetaCoeff_one (ε : ℝ) (ℓ : ℕ) : coulombEnergyBetaCoeff ε ℓ 1 = 0 := by
  rw [coulombEnergyBetaCoeff]

/-- The recurrence of the `β_k` (DLMF 33.19.7) at `k + 2`:
`β_{k+2} = β_{k+1} - ¼ (k + 1)(k - 2ℓ) ε β_k - ½ (k + 1) ε γ_k`. -/
theorem coulombEnergyBetaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombEnergyBetaCoeff ε ℓ (k + 2) =
      coulombEnergyBetaCoeff ε ℓ (k + 1) -
          ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * ε * coulombEnergyBetaCoeff ε ℓ k / 4 -
        ((k : ℝ) + 1) * ε * coulombEnergyGammaCoeff ε ℓ k / 2 := by
  rw [coulombEnergyBetaCoeff]

/-- At `ε = 0` every `β_k` is `0`. -/
@[simp]
theorem coulombEnergyBetaCoeff_zero_left (ℓ k : ℕ) : coulombEnergyBetaCoeff 0 ℓ k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact coulombEnergyBetaCoeff_zero 0 ℓ
    | 1 => exact coulombEnergyBetaCoeff_one 0 ℓ
    | k + 2 => rw [coulombEnergyBetaCoeff_add_two, ih (k + 1) (by omega)]; ring

/-! ### The coefficients `δ_k` -/

/-- The coefficients `δ_k` of the power series part of the irregular Coulomb function
`h(ε, ℓ; r)` (DLMF 33.19.5–33.19.6): `δ₀ = (β_{2ℓ+1} - 2(ψ(2ℓ + 2) + ψ(1)) A) α₀`,
`δ₁ = (β_{2ℓ+2} - 2(ψ(2ℓ + 3) + ψ(2)) A) α₁` and
`k(k + 2ℓ + 1) δ_k + 2δ_{k-1} + ε δ_{k-2} + 2(2k + 2ℓ + 1) A α_k = 0` for `k ≥ 2`, with
`A = A(ε, ℓ)`, the coefficients `α_k` of `f(ε, ℓ; r)` and the digamma function `ψ`, which is real
at the positive integers. -/
def coulombEnergyDeltaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 =>
      (coulombEnergyBetaCoeff ε ℓ (2 * ℓ + 1) -
          2 * ((Complex.digamma (2 * (ℓ : ℂ) + 2)).re + (Complex.digamma 1).re) *
            coulombEnergyA ε ℓ) *
        coulombEnergyCoeff ε ℓ 0
  | 1 =>
      (coulombEnergyBetaCoeff ε ℓ (2 * ℓ + 2) -
          2 * ((Complex.digamma (2 * (ℓ : ℂ) + 3)).re + (Complex.digamma 2).re) *
            coulombEnergyA ε ℓ) *
        coulombEnergyCoeff ε ℓ 1
  | k + 2 =>
      -(2 * coulombEnergyDeltaCoeff ε ℓ (k + 1) + ε * coulombEnergyDeltaCoeff ε ℓ k +
          2 * (2 * (k : ℝ) + 2 * ℓ + 5) * coulombEnergyA ε ℓ * coulombEnergyCoeff ε ℓ (k + 2)) /
        (((k + 2) * (k + 2 * ℓ + 3) : ℕ) : ℝ)

/-- `δ₀ = (β_{2ℓ+1} - 2(ψ(2ℓ + 2) + ψ(1)) A(ε, ℓ)) α₀`. -/
@[simp]
theorem coulombEnergyDeltaCoeff_zero (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyDeltaCoeff ε ℓ 0 =
      (coulombEnergyBetaCoeff ε ℓ (2 * ℓ + 1) -
          2 * ((Complex.digamma (2 * (ℓ : ℂ) + 2)).re + (Complex.digamma 1).re) *
            coulombEnergyA ε ℓ) *
        coulombEnergyCoeff ε ℓ 0 := by
  rw [coulombEnergyDeltaCoeff]

/-- `δ₁ = (β_{2ℓ+2} - 2(ψ(2ℓ + 3) + ψ(2)) A(ε, ℓ)) α₁`. -/
@[simp]
theorem coulombEnergyDeltaCoeff_one (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyDeltaCoeff ε ℓ 1 =
      (coulombEnergyBetaCoeff ε ℓ (2 * ℓ + 2) -
          2 * ((Complex.digamma (2 * (ℓ : ℂ) + 3)).re + (Complex.digamma 2).re) *
            coulombEnergyA ε ℓ) *
        coulombEnergyCoeff ε ℓ 1 := by
  rw [coulombEnergyDeltaCoeff]

/-- The recurrence of the `δ_k` (DLMF 33.19.5) at `k + 2`, solved for `δ_{k+2}`. -/
theorem coulombEnergyDeltaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombEnergyDeltaCoeff ε ℓ (k + 2) =
      -(2 * coulombEnergyDeltaCoeff ε ℓ (k + 1) + ε * coulombEnergyDeltaCoeff ε ℓ k +
          2 * (2 * (k : ℝ) + 2 * ℓ + 5) * coulombEnergyA ε ℓ * coulombEnergyCoeff ε ℓ (k + 2)) /
        (((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3)) := by
  rw [coulombEnergyDeltaCoeff]
  push_cast
  ring

/-- The recurrence of the coefficients `δ_k` (DLMF 33.19.5), in the form
`(k + 2)(k + 2ℓ + 3) δ_{k+2} + 2 δ_{k+1} + ε δ_k + 2(2k + 2ℓ + 5) A(ε, ℓ) α_{k+2} = 0`. -/
theorem coulombEnergyDeltaCoeff_recurrence (ε : ℝ) (ℓ k : ℕ) :
    ((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3) * coulombEnergyDeltaCoeff ε ℓ (k + 2) +
        2 * coulombEnergyDeltaCoeff ε ℓ (k + 1) + ε * coulombEnergyDeltaCoeff ε ℓ k +
      2 * (2 * (k : ℝ) + 2 * ℓ + 5) * coulombEnergyA ε ℓ * coulombEnergyCoeff ε ℓ (k + 2) = 0 := by
  rw [coulombEnergyDeltaCoeff_add_two]
  field_simp
  ring

end TauCeti
