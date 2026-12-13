/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.LocalDiscriminant.Monic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Prime
import TauCeti.NumberTheory.EulerProduct.ZetaTwo

/-!
# The Euler products of the monic local discriminant factors

For a prime `p`, the local factor `λ_n(p) = ν₀(n, p) + ν₁(n, p)` is the probability that the
discriminant of a monic polynomial of degree `n` over `ℤ_p` is not divisible by `p ^ 2`, where
`ν_j(n, p)` is `TauCeti.monicProportion n p j`. The product `λ_n` of these factors over all
primes is the expected density of monic integer polynomials of degree `n` with squarefree
discriminant. Bhargava, Shankar and Wang prove that it is that density; identifying a global
density with the product of local factors needs a uniform estimate at large primes, which is not
part of this file.

This file defines `λ_n(p)` and `λ_n`, records the local factors that are known in closed form,
and evaluates the product in degree two. In degrees `0` and `1` the discriminant is `1`, so every
factor is `1`. At `p = 2` and `n ≥ 2` the factor is `1/2`, since `ν₀(n, 2) = 1/2` and
`ν₁(n, 2) = 0` by Stickelberger's congruence. For a monic quadratic at odd `p`,
`λ₂(p) = (1 - 1/p) + p⁻¹(1 - 1/p) = 1 - 1/p²`. Hence
`λ₂ = (1/2) ∏_{p odd} (1 - 1/p²) = (1/2) (4/3) (6/π²) = 4/π²`, using Euler's product
`∏ₚ (1 - 1/p²) = 6/π²` (`TauCeti.hasProd_one_sub_one_div_prime_sq`).

## Main definitions

* `TauCeti.monicLocalFactor n p`: the local factor `λ_n(p) = ν₀(n, p) + ν₁(n, p)`.
* `TauCeti.monicEulerProduct n`: the product `λ_n` of the factors `λ_n(p)` over all primes `p`.

## Main results

* `TauCeti.monicLocalFactor_pos`: every local factor at a prime is positive.
* `TauCeti.monicLocalFactor_of_le_one`, `TauCeti.monicEulerProduct_of_le_one`: in degrees `0` and
  `1` every factor, and hence the product, is `1`.
* `TauCeti.monicLocalFactor_of_eq_two`: `λ_n(2) = 1/2` for `n ≥ 2`.
* `TauCeti.monicLocalFactor_quadratic_of_odd`: `λ₂(p) = 1 - 1/p²` for odd `p`.
* `TauCeti.hasProd_monicLocalFactor_two`, `TauCeti.monicEulerProduct_two`: the factors `λ₂(p)`
  have convergent product `λ₂ = 4/π²`.

## References

* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants I*,
  Invent. Math. 228 (2022), §1 (the constants `λ_n(p)` and `λ_n`).
* A. Ash, J. Brakenhoff and T. Zarrabi, *Equality of polynomial and field discriminants*,
  Experiment. Math. 16 (2007), §6.
-/

public section

open Real

namespace TauCeti

/-- The local factor `λ_n(p) = ν₀(n, p) + ν₁(n, p)`. For a prime `p` it is the probability that
the discriminant of a monic polynomial of degree `n` over `ℤ_p` is not divisible by `p ^ 2`. -/
noncomputable def monicLocalFactor (n : ℕ) (p : ℕ+) : ℝ :=
  monicProportion n p 0 + monicProportion n p 1

/-- `λ_n(p)` is the sum of the proportions `ν₀(n, p)` and `ν₁(n, p)`. -/
theorem monicLocalFactor_def (n : ℕ) (p : ℕ+) :
    monicLocalFactor n p = monicProportion n p 0 + monicProportion n p 1 :=
  (rfl)

/-- In degrees `0` and `1` the discriminant is `1`, so at every modulus `p > 1` the local factor
`λ_n(p)` is `1`. -/
theorem monicLocalFactor_of_le_one {n : ℕ} (hn : n ≤ 1) {p : ℕ+} (hp : p ≠ 1) :
    monicLocalFactor n p = 1 := by
  simp [monicLocalFactor_def, monicProportion_of_le_one hn hp]

/-- The local factor `λ_n(p)` at a prime `p` is positive. -/
theorem monicLocalFactor_pos (n : ℕ) {p : ℕ+} (hp : (p : ℕ).Prime) : 0 < monicLocalFactor n p := by
  rcases le_or_gt n 1 with hn | hn
  · rw [monicLocalFactor_of_le_one hn fun h ↦ hp.ne_one (by simp [h])]
    exact one_pos
  · rw [monicLocalFactor_def, monicProportion_zero_eq_one_sub_one_div hn hp]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by positivity)).2 hp1
    linarith [monicProportion_nonneg n p 1]

/-- **The local factor at two.** For `n ≥ 2`, `λ_n(2) = 1/2`: the discriminant is odd for half of
the monic polynomials over `ℤ₂`, and it never has `2`-adic valuation exactly one. -/
theorem monicLocalFactor_of_eq_two {n : ℕ} (hn : 2 ≤ n) {p : ℕ+} (hp : (p : ℕ) = 2) :
    monicLocalFactor n p = 1 / 2 := by
  have hp' : (p : ℝ) = 2 := by exact_mod_cast hp
  rw [monicLocalFactor_def, monicProportion_zero_eq_one_sub_one_div hn (hp ▸ Nat.prime_two),
    monicProportion_one_eq_zero_of_eq_two hp, hp']
  norm_num

/-- **The quadratic local factor at odd moduli.** For odd `p`, `λ₂(p) = 1 - 1/p²`, since
`ν₀(2, p) = 1 - 1/p` and `ν₁(2, p) = p⁻¹ (1 - 1/p)`. For an odd prime `p` these are the
proportions of monic quadratics over `ℤ_p` whose discriminant is a unit and has valuation exactly
one, respectively. -/
theorem monicLocalFactor_quadratic_of_odd {p : ℕ+} (hodd : Odd (p : ℕ)) :
    monicLocalFactor 2 p = 1 - 1 / (p : ℝ) ^ 2 := by
  rw [monicLocalFactor_def, monicProportion_quadratic_eq_one_sub_one_div_div_pow hodd,
    monicProportion_quadratic_eq_one_sub_one_div_div_pow hodd]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The product `λ_n = ∏ₚ λ_n(p)` of the local factors `λ_n(p) = ν₀(n, p) + ν₁(n, p)` over all
primes `p`. As a `tprod`, it is `1` when the factors have no convergent product. -/
noncomputable def monicEulerProduct (n : ℕ) : ℝ :=
  ∏' p : Nat.Primes, monicLocalFactor n p

/-- `λ_n` is the product over all primes of the local factors `λ_n(p)`. -/
theorem monicEulerProduct_def (n : ℕ) :
    monicEulerProduct n = ∏' p : Nat.Primes, monicLocalFactor n p :=
  (rfl)

/-- In degrees `0` and `1` every local factor is `1`, so `λ_n = 1`. -/
theorem monicEulerProduct_of_le_one {n : ℕ} (hn : n ≤ 1) : monicEulerProduct n = 1 := by
  rw [monicEulerProduct_def]
  refine (tprod_congr fun p ↦ monicLocalFactor_of_le_one hn fun h ↦ ?_).trans tprod_one
  exact p.prop.ne_one (by rw [← Nat.Primes.coe_pnat_nat, h, PNat.one_coe])

/-- **The quadratic Euler product.** The local factors `λ₂(p)`, equal to `1/2` at `p = 2` and to
`1 - 1/p²` at odd primes, have product `4/π²`. -/
theorem hasProd_monicLocalFactor_two :
    HasProd (fun p : Nat.Primes ↦ monicLocalFactor 2 p) (4 / π ^ 2) := by
  -- `λ₂(p)` is `1 - 1/p²` times a correction factor that is `2/3` at `p = 2` and `1` elsewhere.
  set two : Nat.Primes := ⟨2, Nat.prime_two⟩ with htwo
  have hfactor (p : Nat.Primes) : monicLocalFactor 2 p =
      (1 - 1 / (p : ℝ) ^ 2) * (if p = two then 2 / 3 else 1) := by
    split_ifs with h
    · have hp2 : (p : ℕ) = 2 := by rw [h, htwo]
      rw [monicLocalFactor_of_eq_two le_rfl (by rw [Nat.Primes.coe_pnat_nat, hp2]), hp2]
      norm_num
    · have hp : ((p : ℕ+) : ℕ).Prime := by rw [Nat.Primes.coe_pnat_nat]; exact p.prop
      have hp2 : ((p : ℕ+) : ℕ) ≠ 2 := fun h' ↦
        h (Subtype.ext (by rwa [Nat.Primes.coe_pnat_nat] at h'))
      rw [mul_one, monicLocalFactor_quadratic_of_odd (hp.odd_of_ne_two hp2),
        Nat.Primes.coe_pnat_nat]
  have hcorr : HasProd (fun p : Nat.Primes ↦ if p = two then (2 / 3 : ℝ) else 1) (2 / 3) :=
    hasProd_ite_eq two _
  convert hasProd_one_sub_one_div_prime_sq.mul hcorr using 1
  · exact funext hfactor
  · field_simp
    norm_num

/-- **The quadratic Euler product.** `λ₂ = ∏ₚ λ₂(p) = 4/π²`. -/
theorem monicEulerProduct_two : monicEulerProduct 2 = 4 / π ^ 2 :=
  hasProd_monicLocalFactor_two.tprod_eq

end TauCeti
