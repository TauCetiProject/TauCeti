/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.Kummer
public import TauCeti.RingTheory.LaurentSeries.BoundedDenominators
import TauCeti.RingTheory.PowerSeries.Binomial.Integrality
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Bounded denominators of the branches of the Fermat cover of the `λ`-line

For `n ≥ 1` the Fermat curve `uⁿ + vⁿ = 1` is a cover of the `λ`-line through `λ = uⁿ`, so
`vⁿ = 1 - λ`. Near the cusp `∞` its two coordinates have normalized branches, expansions in the
nome `q = exp (π i τ)` or in its root `t = q ^ (1 / n)`. Write `x = λ / 16 = q - 8 q² + ⋯`, the
integral series `TauCeti.ModularForm.modularLambdaCoordinate`, which is the width-two
`q`-expansion of `λ / 16` (`TauCeti.ModularForm.modularLambdaCoordinate_map_eq_qExpansion`).

* `u = 16 ^ (1 / n) x_n(t)`, where `x_n` is the Kummer coordinate
  `TauCeti.ModularForm.modularLambdaKummerCoordinate n`, with `x_n(t) ^ n = x(t ^ n)`.
* `v = (1 - 16 x) ^ (1 / n)`, the binomial root `TauCeti.ModularForm.oneSubModularLambdaRoot n`
  of the integral series `1 - 16 x = 1 - 16 q + 128 q² - ⋯`, a series in `q`.

They satisfy the Fermat relation `16 x_n(t) ^ n + v(t ^ n) ^ n = 1`
(`sixteen_mul_modularLambdaKummerCoordinate_pow_add_expand_oneSubModularLambdaRoot_pow`).

This file proves that each branch has bounded denominators exactly when `n ∣ 8`
(`TauCeti.ModularForm.hasBoundedDenominators_oneSubModularLambdaRoot_iff`,
`TauCeti.ModularForm.hasBoundedDenominators_modularLambdaKummerCoordinate_iff`), the same
exponents `1, 2, 4, 8` for both. Calegari, Dimitrov and Tang observe that these are exactly the
`n` for which the Fermat cover corresponds to a congruence subgroup, in accordance with their
unbounded denominators theorem; this file proves the statement about denominators only.

In both cases a power of the branch is integral, so by the root property of bounded denominators
(`HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_isInteger_coeff_pow`) the branch has
bounded denominators exactly when it is integral. For `v` the coefficient of `q²` is
`128 / n²` (`TauCeti.ModularForm.coeff_two_oneSubModularLambdaRoot`), an integer only when
`n ∣ 8`. Conversely `1 - 16 x = 1 + 2⁴ (-x)` has the integral binomial eighth root
(`PowerSeries.coeff_binomialPow_inv_pow_mem`), and for `n ∣ 8` the branch `v` is a power of it.
For instance `v = 1 - 8 q + 32 q² + ⋯` for `n = 2`, while for `n = 16` the coefficient of `q²` is
`1/2`.

## Main definitions

* `TauCeti.ModularForm.oneSubModularLambdaRoot n`: the binomial root `(1 - 16 x) ^ (1 / n)`, the
  normalized branch of `(1 - λ) ^ (1 / n)` at `∞`.

## Main results

* `TauCeti.ModularForm.pow_eq_iff_eq_oneSubModularLambdaRoot`: for `n ≥ 1` it is the unique series
  with constant coefficient `1` whose `n`-th power is `1 - 16 x`.
* `TauCeti.ModularForm.oneSubModularLambdaRoot_mul_pow`: the branches are compatible,
  `v_(m k) ^ k = v_m`.
* `TauCeti.ModularForm.forall_coeff_oneSubModularLambdaRoot_mem_range_iff`: the branch has
  integral coefficients exactly when `n ∣ 8`.
* `TauCeti.ModularForm.hasBoundedDenominators_oneSubModularLambdaRoot_iff`: the branch has
  bounded denominators exactly when `n ∣ 8`.
* `TauCeti.ModularForm.hasBoundedDenominators_modularLambdaKummerCoordinate_iff`: the Kummer
  coordinate `x_n` has bounded denominators exactly when `n ∣ 8`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, p. 628 and §1.1.3, p. 631.
-/

public noncomputable section

open PowerSeries

namespace TauCeti.ModularForm

/-- The integral series `1 - 16 x = 1 - 16 q + 128 q² - ⋯`, read over `ℚ`, where
`x = λ / 16` is the normalized modular lambda series. -/
private abbrev oneSubSixteenMul : ℚ⟦X⟧ :=
  map (Int.castRingHom ℚ) (1 - 16 * modularLambdaCoordinate.toPowerSeries)

private theorem constantCoeff_oneSubSixteenMul : constantCoeff oneSubSixteenMul = 1 := by
  simp

/-- The normalized branch `v = (1 - 16 x) ^ (1 / n)` of `(1 - λ) ^ (1 / n)` at `∞`, a series in the
nome `q = exp (π i τ)`, where `x = λ / 16` is the normalized modular lambda series
`TauCeti.ModularForm.modularLambdaCoordinate`. For `n ≥ 1` it is the unique series with constant
coefficient `1` whose `n`-th power is `1 - 16 x`
(`TauCeti.ModularForm.pow_eq_iff_eq_oneSubModularLambdaRoot`); at `n = 0` it is `1`. -/
def oneSubModularLambdaRoot (n : ℕ) : ℚ⟦X⟧ :=
  (map (Int.castRingHom ℚ) (1 - 16 * modularLambdaCoordinate.toPowerSeries)).binomialPow
    (n : ℚ)⁻¹

/-- The branch `v` is the binomial power of `1 - 16 x` with exponent `1 / n`. -/
theorem oneSubModularLambdaRoot_def (n : ℕ) :
    oneSubModularLambdaRoot n =
      (map (Int.castRingHom ℚ) (1 - 16 * modularLambdaCoordinate.toPowerSeries)).binomialPow
        (n : ℚ)⁻¹ := (rfl)

/-- The branch `v` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_oneSubModularLambdaRoot (n : ℕ) :
    constantCoeff (oneSubModularLambdaRoot n) = 1 :=
  constantCoeff_binomialPow constantCoeff_oneSubSixteenMul _

/-- **The defining identity of the branch**: `vⁿ = 1 - 16 x`. -/
theorem oneSubModularLambdaRoot_pow (n : ℕ) [NeZero n] :
    oneSubModularLambdaRoot n ^ n =
      map (Int.castRingHom ℚ) (1 - 16 * modularLambdaCoordinate.toPowerSeries) := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [oneSubModularLambdaRoot_def, pow_binomialPow constantCoeff_oneSubSixteenMul, nsmul_eq_mul,
    mul_inv_cancel₀ hn, binomialPow_one constantCoeff_oneSubSixteenMul]

/-- **Uniqueness of the branch**: for `n ≥ 1`, the branch `v = (1 - 16 x) ^ (1 / n)` is the only
series with constant coefficient `1` whose `n`-th power is `1 - 16 x`. -/
theorem pow_eq_iff_eq_oneSubModularLambdaRoot (n : ℕ) [NeZero n] {u : ℚ⟦X⟧}
    (hu : constantCoeff u = 1) :
    u ^ n = map (Int.castRingHom ℚ) (1 - 16 * modularLambdaCoordinate.toPowerSeries) ↔
      u = oneSubModularLambdaRoot n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ oneSubModularLambdaRoot_pow n⟩
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [oneSubModularLambdaRoot_def, ← h, binomialPow_pow hu, nsmul_eq_mul, mul_inv_cancel₀ hn,
    binomialPow_one hu]

/-- At `n = 1` the branch is `1 - 16 x` itself. -/
@[simp]
theorem oneSubModularLambdaRoot_one :
    oneSubModularLambdaRoot 1 =
      map (Int.castRingHom ℚ) (1 - 16 * modularLambdaCoordinate.toPowerSeries) := by
  simpa using oneSubModularLambdaRoot_pow 1

/-- **Compatibility of the branches**: `v_(m k) ^ k = v_m`. -/
theorem oneSubModularLambdaRoot_mul_pow (m k : ℕ) [NeZero k] :
    oneSubModularLambdaRoot (m * k) ^ k = oneSubModularLambdaRoot m := by
  have hk : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [oneSubModularLambdaRoot_def, oneSubModularLambdaRoot_def,
    pow_binomialPow constantCoeff_oneSubSixteenMul, nsmul_eq_mul, Nat.cast_mul, mul_inv, mul_comm,
    mul_assoc, inv_mul_cancel₀ hk, mul_one]

/-- The coefficient of `q` in the branch `v = (1 - 16 x) ^ (1 / n)` is `-16 / n`. -/
@[simp]
theorem coeff_one_oneSubModularLambdaRoot (n : ℕ) :
    coeff 1 (oneSubModularLambdaRoot n) = -16 / n := by
  rw [oneSubModularLambdaRoot_def, coeff_one_binomialPow constantCoeff_oneSubSixteenMul]
  simp [map_ofNat, coeff_one_modularLambdaCoordinate]
  ring

/-- The coefficient of `q²` in the branch `v = (1 - 16 x) ^ (1 / n)` is `128 / n²`. -/
@[simp]
theorem coeff_two_oneSubModularLambdaRoot (n : ℕ) :
    coeff 2 (oneSubModularLambdaRoot n) = 128 / n ^ 2 := by
  rw [oneSubModularLambdaRoot_def, coeff_two_binomialPow constantCoeff_oneSubSixteenMul]
  simp only [map_sub, map_one, map_mul, map_ofNat, coeff_one, coeff_ofNat_mul, coeff_map,
    coeff_one_modularLambdaCoordinate, coeff_two_modularLambdaCoordinate, Ring.choose_eq_smul,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, smul_eq_mul]
  rcases eq_or_ne (n : ℚ) 0 with hn | hn
  · simp [hn]
  field_simp
  norm_num
  ring

/-- **Integrality of the branch**: for `n ≥ 1`, the branch `v = (1 - 16 x) ^ (1 / n)` has
integral coefficients exactly when `n ∣ 8`. For `n ∣ 8` it is a power of the integral eighth root
of `1 - 16 x`; otherwise its coefficient `128 / n²` of `q²` is not an integer. -/
theorem forall_coeff_oneSubModularLambdaRoot_mem_range_iff (n : ℕ) [NeZero n] :
    (∀ k, coeff k (oneSubModularLambdaRoot n) ∈ (Int.castRingHom ℚ).range) ↔ n ∣ 8 := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · -- the coefficient `128 / n²` of `q²` is an integer `a`, so `n² ∣ 128`
    obtain ⟨a, ha⟩ := h 2
    rw [coeff_two_oneSubModularLambdaRoot, eq_div_iff (pow_ne_zero 2 hn), eq_intCast] at ha
    have hdvd : n ^ 2 ∣ 128 := Int.natCast_dvd_natCast.mp
      ⟨a, by rw [mul_comm]; exact_mod_cast ha.symm⟩
    have hle : n ≤ 11 := by nlinarith [Nat.le_of_dvd (by norm_num) hdvd]
    interval_cases n <;> simp_all
  · -- `1 - 16 x = 1 + 2⁴ (-x)` has an integral binomial eighth root, and `v` is a power of it
    have h8 := coeff_binomialPow_inv_pow_mem (R := (Int.castRingHom ℚ).range)
      (g := -map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries) (by simp)
      (fun j ↦ by rw [map_neg, coeff_map]; exact neg_mem (RingHom.mem_range_self _ _)) 2 3
    have hf : 1 + ((2 : ℕ) : ℚ⟦X⟧) ^ (3 + 1) * -map (Int.castRingHom ℚ)
        modularLambdaCoordinate.toPowerSeries = oneSubSixteenMul := by
      simp only [map_sub, map_one, map_mul, map_ofNat]
      ring
    rw [hf, show (((2 : ℕ) : ℚ) ^ 3)⁻¹ = ((8 : ℕ) : ℚ)⁻¹ by norm_num, ← oneSubModularLambdaRoot_def,
      ← mem_map_range] at h8
    have : NeZero k := ⟨by rintro rfl; simp at hk⟩
    rw [← mem_map_range, ← oneSubModularLambdaRoot_mul_pow n k, ← hk]
    exact pow_mem h8 k

/-- **Bounded denominators of the branch `v`**: for `n ≥ 1`, the branch
`v = (1 - 16 x) ^ (1 / n)` of `(1 - λ) ^ (1 / n)` has bounded denominators exactly when `n ∣ 8`.
Since `vⁿ` is integral, bounded denominators force `v` to be integral. -/
theorem hasBoundedDenominators_oneSubModularLambdaRoot_iff (n : ℕ) [NeZero n] :
    (HahnSeries.ofPowerSeries ℤ ℚ (oneSubModularLambdaRoot n)).HasBoundedDenominators ℤ ↔
      n ∣ 8 := by
  have hpow (j : ℕ) : IsLocalization.IsInteger ℤ (coeff j (oneSubModularLambdaRoot n ^ n)) := by
    rw [oneSubModularLambdaRoot_pow, coeff_map]
    exact RingHom.mem_rangeS_self _ _
  rw [HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_isInteger_coeff_pow (NeZero.ne n) hpow,
    ← forall_coeff_oneSubModularLambdaRoot_mem_range_iff]
  simp [IsLocalization.IsInteger]

/-- **Bounded denominators of the branch `u`**: for `n ≥ 1`, the Kummer coordinate `x_n`, with
`x_n(t) ^ n = x(t ^ n)`, has bounded denominators exactly when `n ∣ 8`. Since `x_n ^ n` is
integral, bounded denominators force `x_n` to be integral. -/
theorem hasBoundedDenominators_modularLambdaKummerCoordinate_iff (n : ℕ) [NeZero n] :
    (HahnSeries.ofPowerSeries ℤ ℚ (modularLambdaKummerCoordinate n)).HasBoundedDenominators ℤ ↔
      n ∣ 8 := by
  have hpow (j : ℕ) :
      IsLocalization.IsInteger ℤ (coeff j (modularLambdaKummerCoordinate n ^ n)) := by
    rw [modularLambdaKummerCoordinate_pow, ← map_expand, coeff_map]
    exact RingHom.mem_rangeS_self _ _
  rw [HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_isInteger_coeff_pow (NeZero.ne n) hpow,
    ← forall_coeff_modularLambdaKummerCoordinate_mem_range_iff]
  simp [IsLocalization.IsInteger]

/-- **The Fermat relation** `16 x_n(t) ^ n + v(t ^ n) ^ n = 1` between the Kummer coordinate
`x_n` and the branch `v = (1 - 16 x) ^ (1 / n)`: the normalized branches `u = 16 ^ (1 / n) x_n` and
`v` lie on the Fermat curve `uⁿ + vⁿ = 1`. -/
theorem sixteen_mul_modularLambdaKummerCoordinate_pow_add_expand_oneSubModularLambdaRoot_pow
    (n : ℕ) [NeZero n] :
    16 * modularLambdaKummerCoordinate n ^ n +
      expand n (NeZero.ne n) (oneSubModularLambdaRoot n) ^ n = 1 := by
  rw [← map_pow, oneSubModularLambdaRoot_pow, modularLambdaKummerCoordinate_pow]
  simp [map_ofNat]

end TauCeti.ModularForm
