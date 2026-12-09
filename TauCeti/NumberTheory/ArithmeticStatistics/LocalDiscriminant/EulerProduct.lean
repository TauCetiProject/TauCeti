/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.LocalDiscriminant.Monic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Prime
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.SumPrimeReciprocals
import TauCeti.Analysis.SpecialFunctions.Log.Summable
import TauCeti.NumberTheory.ArithmeticStatistics.LocalDiscriminant.ValuationOne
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

This file defines `λ_n(p)` and `λ_n`, computes the local factors in closed form, shows that each
product converges to a positive number, evaluates the product in degree two, and computes its limit
as the degree grows. In degrees `0` and `1` the discriminant is `1`, so every
factor is `1`. At `p = 2` and `n ≥ 2` the factor is `1/2`, since `ν₀(n, 2) = 1/2` and
`ν₁(n, 2) = 0` by Stickelberger's congruence. For a monic quadratic at odd `p`,
`λ₂(p) = (1 - 1/p) + p⁻¹(1 - 1/p) = 1 - 1/p²`. Hence
`λ₂ = (1/2) ∏_{p odd} (1 - 1/p²) = (1/2) (4/3) (6/π²) = 4/π²`, using Euler's product
`∏ₚ (1 - 1/p²) = 6/π²` (`TauCeti.hasProd_one_sub_one_div_prime_sq`).

For odd `p` and `n ≥ 3`, the formula for `ν₁(n, p)`
(`TauCeti.monicProportion_one_eq_of_three_le`) gives
`λ_n(p) = 1 - (3 p ^ (n - 1) - p ^ (n - 2) + (-1) ^ n (p - 1) ^ 2) / (p ^ n (p + 1))`. In every
degree `|λ_n(p) - 1| ≤ 4/p²`, so the product `λ_n` converges and is positive. The bound is
uniform in `n`, and `λ_n(p)` tends to `1 - (3p - 1) / (p² (p + 1))` at odd `p` as `n → ∞`, so the
degree limit and the product over the primes may be exchanged: `λ_n` tends to `1/2` times the
product over odd primes of these limiting factors.

## Main definitions

* `TauCeti.monicLocalFactor n p`: the local factor `λ_n(p) = ν₀(n, p) + ν₁(n, p)`.
* `TauCeti.monicEulerProduct n`: the product `λ_n` of the factors `λ_n(p)` over all primes `p`.

## Main results

* `TauCeti.monicLocalFactor_pos`: every local factor at a prime is positive.
* `TauCeti.monicLocalFactor_of_le_one`, `TauCeti.monicEulerProduct_of_le_one`: in degrees `0` and
  `1` every factor, and hence the product, is `1`.
* `TauCeti.monicLocalFactor_of_eq_two`: `λ_n(2) = 1/2` for `n ≥ 2`.
* `TauCeti.monicLocalFactor_quadratic_of_odd`: `λ₂(p) = 1 - 1/p²` for odd `p`.
* `TauCeti.monicLocalFactor_of_three_le`: the closed form of `λ_n(p)` for odd `p` and `n ≥ 3`.
* `TauCeti.abs_monicLocalFactor_sub_one_le`: `|λ_n(p) - 1| ≤ 4/p²` at every prime and degree.
* `TauCeti.multipliable_monicLocalFactor`, `TauCeti.hasProd_monicLocalFactor`,
  `TauCeti.monicEulerProduct_pos`: the factors `λ_n(p)` have convergent product `λ_n > 0`.
* `TauCeti.hasProd_monicLocalFactor_two`, `TauCeti.monicEulerProduct_two`: the factors `λ₂(p)`
  have convergent product `λ₂ = 4/π²`.
* `TauCeti.tendsto_monicLocalFactor`, `TauCeti.tendsto_monicEulerProduct`: the limits of `λ_n(p)`
  and of `λ_n` as `n → ∞`.

## References

* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants I*,
  Invent. Math. 228 (2022), §1 (the constants `λ_n(p)`, `λ_n` and their limit as `n → ∞`).
* A. Ash, J. Brakenhoff and T. Zarrabi, *Equality of polynomial and field discriminants*,
  Experiment. Math. 16 (2007), §6.
-/

public section

open Filter Real Topology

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

/-- **The local factor in degree at least three.** For odd `p` and `n ≥ 3`,
`λ_n(p) = 1 - (3 p ^ (n - 1) - p ^ (n - 2) + (-1) ^ n (p - 1) ^ 2) / (p ^ n (p + 1))`. For a
prime `p` this is the probability that the discriminant of a monic polynomial of degree `n` over
`ℤ_p` is not divisible by `p ^ 2`; for instance `λ₄(3) = 62/81`. -/
theorem monicLocalFactor_of_three_le {n : ℕ} (hn : 3 ≤ n) {p : ℕ+} (hp : (p : ℕ).Prime)
    (hp2 : (p : ℕ) ≠ 2) :
    monicLocalFactor n p = 1 - (3 * (p : ℝ) ^ (n - 1) - (p : ℝ) ^ (n - 2) +
      (-1) ^ n * ((p : ℝ) - 1) ^ 2) / ((p : ℝ) ^ n * ((p : ℝ) + 1)) := by
  rw [monicLocalFactor_def, monicProportion_zero_eq_one_sub_one_div (by omega) hp,
    monicProportion_one_eq_of_three_le hn hp hp2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show (2 : ℤ) - ((m + 3 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast, neg_pow, mul_inv, ← inv_pow, inv_neg_one, show m + 3 - 1 = m + 2 by omega,
    show m + 3 - 2 = m + 1 by omega, show (-1 : ℝ) ^ (m + 3) = (-1) ^ (m + 1) by ring]
  generalize (-1 : ℝ) ^ (m + 1) = s
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- For odd `p` and `n ≥ 3`, `λ_n(p)` differs from `1 - (3 p - 1) / (p ^ 2 (p + 1))` by
`-(p - 1) ^ 2 (-1/p) ^ n / (p + 1)`, which tends to `0` as `n` grows. -/
private theorem monicLocalFactor_eq_sub_mul_pow {n : ℕ} (hn : 3 ≤ n) {p : ℕ+}
    (hp : (p : ℕ).Prime) (hp2 : (p : ℕ) ≠ 2) :
    monicLocalFactor n p = 1 - (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) -
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) * (-1 / (p : ℝ)) ^ n := by
  rw [monicLocalFactor_of_three_le hn hp hp2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, div_pow]
  generalize (-1 : ℝ) ^ (m + 3) = s
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The defect of the local factors.** At every prime `p` and in every degree `n`,
`|λ_n(p) - 1| ≤ 4 / p ^ 2`. -/
theorem abs_monicLocalFactor_sub_one_le (n : ℕ) {p : ℕ+} (hp : (p : ℕ).Prime) :
    |monicLocalFactor n p - 1| ≤ 4 / (p : ℝ) ^ 2 := by
  have hp3 : (3 : ℝ) ≤ p ∨ (p : ℕ) = 2 := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact .inr h
    · have := hp.two_le
      exact .inl (by exact_mod_cast (show 3 ≤ (p : ℕ) by omega))
  rcases le_or_gt n 1 with hn | hn
  · rw [monicLocalFactor_of_le_one hn fun h ↦ hp.ne_one (by simp [h])]
    simp only [sub_self, abs_zero]
    positivity
  rcases hp3 with hp3 | hp2
  swap
  · rw [monicLocalFactor_of_eq_two hn hp2, show (p : ℝ) = 2 by exact_mod_cast hp2]
    norm_num [abs_of_neg]
  have hp2 : (p : ℕ) ≠ 2 := fun h ↦ by
    rw [show (p : ℝ) = 2 by exact_mod_cast h] at hp3
    norm_num at hp3
  have hp0 : (0 : ℝ) < p := by linarith
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
  · rw [monicLocalFactor_quadratic_of_odd (hp.odd_of_ne_two hp2), sub_sub_cancel_left, abs_neg,
      abs_of_pos (by positivity)]
    gcongr
    norm_num
  -- In degree at least three, `λ_n(p) - 1 = -a - b (-1/p) ^ n` with `|(-1/p) ^ n| ≤ 1/p ^ 3`.
  rw [monicLocalFactor_eq_sub_mul_pow hn3 hp hp2]
  have hpow : |(-1 / (p : ℝ)) ^ n| ≤ 1 / (p : ℝ) ^ 3 := by
    rw [abs_pow, abs_div, abs_neg, abs_one, abs_of_pos hp0, div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) hn3)
  have ha : 0 ≤ (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) := by
    apply div_nonneg <;> nlinarith
  have hb : 0 ≤ ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) := by positivity
  calc |1 - (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) -
        ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) * (-1 / (p : ℝ)) ^ n - 1|
      = |(3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) +
          ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) * (-1 / (p : ℝ)) ^ n| := by
        rw [← abs_neg]
        ring_nf
    _ ≤ (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) +
          ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) * (1 / (p : ℝ) ^ 3) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
        gcongr
    _ ≤ 4 / (p : ℝ) ^ 2 := by
        rw [div_mul_div_comm, mul_one, div_add_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ (p : ℝ) ^ 4 := by positivity
        nlinarith [this, hp0, sq_nonneg ((p : ℝ) ^ 2)]

/-- The defects `4 / p ^ 2` of the local factors are summable over the primes. -/
private theorem summable_four_div_prime_sq :
    Summable fun p : Nat.Primes ↦ 4 / ((p : ℕ+) : ℝ) ^ 2 := by
  have h : Summable fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).subtype _
  exact (h.mul_left 4).congr fun p ↦ by rw [Nat.Primes.coe_pnat_nat, mul_one_div]

/-- **Convergence of the Euler product.** In every degree `n`, the local factors `λ_n(p)` have a
convergent product over the primes, since `|λ_n(p) - 1| ≤ 4 / p ^ 2`. -/
theorem multipliable_monicLocalFactor (n : ℕ) :
    Multipliable fun p : Nat.Primes ↦ monicLocalFactor n p := by
  have hsum : Summable fun p : Nat.Primes ↦ |monicLocalFactor n p - 1| :=
    summable_four_div_prime_sq.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun p ↦ abs_monicLocalFactor_sub_one_le n p.prop
  exact Real.multipliable_of_summable_log (fun p ↦ monicLocalFactor_pos n p.prop)
    (summable_log_of_summable_abs_sub_one hsum)

/-- The local factors `λ_n(p)` have product `λ_n`. -/
theorem hasProd_monicLocalFactor (n : ℕ) :
    HasProd (fun p : Nat.Primes ↦ monicLocalFactor n p) (monicEulerProduct n) :=
  (multipliable_monicLocalFactor n).hasProd

/-- **Positivity of the Euler product.** In every degree `n`, `λ_n > 0`: the local factors are
positive and `|λ_n(p) - 1| ≤ 4 / p ^ 2`. -/
theorem monicEulerProduct_pos (n : ℕ) : 0 < monicEulerProduct n :=
  tprod_pos_of_summable_abs_sub_one (fun p ↦ monicLocalFactor_pos n p.prop)
    (summable_four_div_prime_sq.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun p ↦ abs_monicLocalFactor_sub_one_le n p.prop)

/-- **The limit of the local factors.** As `n → ∞`, `λ_n(p)` tends to `1/2` at `p = 2` and to
`1 - (3 p - 1) / (p ^ 2 (p + 1))` at odd primes `p`. -/
theorem tendsto_monicLocalFactor {p : ℕ+} (hp : (p : ℕ).Prime) :
    Tendsto (fun n ↦ monicLocalFactor n p) atTop
      (𝓝 (if (p : ℕ) = 2 then 1 / 2 else
        1 - (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)))) := by
  split_ifs with hp2
  · exact tendsto_const_nhds.congr' <|
      (eventually_ge_atTop 2).mono fun n hn ↦ (monicLocalFactor_of_eq_two hn hp2).symm
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlim : Tendsto (fun n ↦ (-1 / (p : ℝ)) ^ n) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_abs_lt_one ?_
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
    exact (div_lt_one (by linarith)).2 hp1
  have := (tendsto_const_nhds (x := 1 - (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)))).sub
    (hlim.const_mul (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)))
  rw [mul_zero, sub_zero] at this
  exact this.congr' <| (eventually_ge_atTop 3).mono fun n hn ↦
    (monicLocalFactor_eq_sub_mul_pow hn hp hp2).symm

/-- **The large-degree limit of the Euler products.** As `n → ∞`, `λ_n` tends to the product over
all primes of the limiting local factors `1/2` at `p = 2` and `1 - (3 p - 1) / (p ^ 2 (p + 1))` at
odd `p`. The degree limit and the product over the primes may be exchanged because
`|λ_n(p) - 1| ≤ 4 / p ^ 2` uniformly in `n`. -/
theorem tendsto_monicEulerProduct :
    Tendsto monicEulerProduct atTop
      (𝓝 (∏' p : Nat.Primes, if (p : ℕ) = 2 then (1 / 2 : ℝ) else
        1 - (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)))) := by
  have h := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := atTop)
    (f := fun n (p : Nat.Primes) ↦ monicLocalFactor n p - 1) summable_four_div_prime_sq
    (fun p ↦ (tendsto_monicLocalFactor (p := p) p.prop).sub_const 1)
    (Eventually.of_forall fun n p ↦ abs_monicLocalFactor_sub_one_le n p.prop)
  simp only [add_sub_cancel, Nat.Primes.coe_pnat_nat] at h
  exact h

end TauCeti
