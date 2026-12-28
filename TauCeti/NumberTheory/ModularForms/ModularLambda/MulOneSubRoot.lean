/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Binomial.Integrality
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# The roots of `λ (1 - λ) / 16` at the cusp `∞`

Write `x = λ / 16 = q - 8 q² + ⋯`, the integral series
`TauCeti.ModularForm.modularLambdaCoordinate` in the nome `q = exp (π i τ)`. The modular function
`h = λ (1 - λ) / 16` has the expansion `x (1 - 16 x) = q - 24 q² + ⋯`
(`TauCeti.ModularForm.modularLambdaCoordinate_mul_one_sub_sixteen_mul_map_eq_qExpansion`). By the
product formulas for `λ / 16` and `1 - λ` it is the integral series
`q (E(q) E(q⁴) / E(q²)²)²⁴`, where `E(q) = ∏_{n ≥ 1} (1 - q^n)` is Euler's function
(`TauCeti.ModularForm.modularLambdaCoordinate_mul_one_sub_sixteen_mul`); in terms of products,
`h = q ∏_{m odd} (1 + q^m)⁻²⁴`.

For `n ≥ 1` put `t = q ^ (1 / n)`. The normalized branch of `h ^ (1 / n)` at `∞` is
`y_n(t) = t w_n(t ^ n)`, where `w_n = (h / q) ^ (1 / n)` is the binomial root of the unit
`h / q = 1 - 24 q + ⋯`. Its coefficient of `t ^ (n + 1)` is `-24 / n`, so `y_n` is integral only
when `n ∣ 24`; conversely, for `n ∣ 24` the root `w_n = (E(q) E(q⁴) / E(q²)²) ^ (24 / n)` is
integral. Hence `y_n` has integral coefficients exactly when `n ∣ 24`
(`TauCeti.ModularForm.forall_coeff_modularLambdaMulOneSubCoordinate_mem_range_iff`). Whether `y_n`
has bounded denominators is decided in
`TauCeti.NumberTheory.ModularForms.UnboundedDenominators.ModularLambdaMulOneSub`.

## Main definitions

* `TauCeti.ModularForm.modularLambdaMulOneSubUnit n`: the binomial root
  `w_n = (h / q) ^ (1 / n)` of the unit `h / q = (x / q) (1 - 16 x)`.
* `TauCeti.ModularForm.modularLambdaMulOneSubCoordinate n`: the branch `y_n(t) = t w_n(t ^ n)` of
  `h ^ (1 / n)`.

## Main results

* `TauCeti.ModularForm.modularLambdaCoordinate_mul_one_sub_sixteen_mul`:
  `x (1 - 16 x) = q (E(q) E(q⁴) / E(q²)²)²⁴` in `ℤ⟦q⟧`.
* `TauCeti.ModularForm.X_mul_pow_eq_iff_eq_modularLambdaMulOneSubUnit`: `w_n` is the unique
  series with constant coefficient `1` such that `q w_n ^ n = x (1 - 16 x)`.
* `TauCeti.ModularForm.forall_coeff_modularLambdaMulOneSubUnit_mem_range_iff`: `w_n` has integral
  coefficients exactly when `n ∣ 24`.
* `TauCeti.ModularForm.pow_eq_expand_iff_eq_modularLambdaMulOneSubCoordinate`: `y_n` is the unique
  series with leading term `t` whose `n`-th power is `h(t ^ n)`.
* `TauCeti.ModularForm.modularLambdaMulOneSubCoordinate_mul_pow`: the branches are compatible,
  `y_(m k)(t) ^ k = y_m(t ^ k)`.
* `TauCeti.ModularForm.forall_coeff_modularLambdaMulOneSubCoordinate_mem_range_iff`: `y_n` has
  integral coefficients exactly when `n ∣ 24`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, (1.0.4), p. 629.
-/

public noncomputable section

open PowerSeries

namespace TauCeti.ModularForm

/-! ### The integral product formula for `x (1 - 16 x)` -/

/-- **The integral product formula for `λ (1 - λ) / 16`**: `x (1 - 16 x) = q P ^ 24` in `ℤ⟦q⟧`,
where `x = λ / 16` is the normalized modular lambda series and `P = E(q) E(q⁴) / E(q²)²` is a
quotient of Euler functions. -/
theorem modularLambdaCoordinate_mul_one_sub_sixteen_mul :
    modularLambdaCoordinate.toPowerSeries * (1 - 16 * modularLambdaCoordinate.toPowerSeries) =
      X * ((pentagonalSeries ℤ) * (pentagonalSeries ℤ).expand 4 (by decide) *
        ((pentagonalSeries ℤ).expand 2 two_ne_zero).invOfUnit 1 ^ 2) ^ 24 := by
  rw [one_sub_sixteen_mul_modularLambdaCoordinate, modularLambdaCoordinate_toPowerSeries]
  ring

/-- The unit `h / q = (x / q) (1 - 16 x)` is the `24`-th power of the integral Euler quotient
`E(q) E(q⁴) / E(q²)²`. -/
private theorem val_unitsEquiv_mul_one_sub_sixteen_mul :
    (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries) =
      ((pentagonalSeries ℤ) * (pentagonalSeries ℤ).expand 4 (by decide) *
        ((pentagonalSeries ℤ).expand 2 two_ne_zero).invOfUnit 1 ^ 2) ^ 24 := by
  refine mul_left_cancel₀ X_ne_zero ?_
  rw [← mul_assoc, FormalCoordinate.X_mul_val_unitsEquiv,
    modularLambdaCoordinate_mul_one_sub_sixteen_mul]

/-- The linear coefficient of the integral unit `h / q = (x / q) (1 - 16 x)` is `-24`. -/
private theorem coeff_one_val_unitsEquiv_mul_one_sub_sixteen_mul :
    coeff 1 ((modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
      (1 - 16 * modularLambdaCoordinate.toPowerSeries)) = -24 := by
  rw [coeff_one_mul]
  simp [FormalCoordinate.coeff_val_unitsEquiv, FormalCoordinate.constantCoeff_val_unitsEquiv,
    map_ofNat]

/-! ### The binomial root of `h / q` -/

/-- The unit `h / q = (x / q) (1 - 16 x)`, read over `ℚ`, has constant coefficient `1`. -/
private theorem constantCoeff_map_unitsEquiv_mul :
    constantCoeff (map (Int.castRingHom ℚ) ((modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
      (1 - 16 * modularLambdaCoordinate.toPowerSeries))) = 1 := by
  simp

/-- The unit `h / q`, read over `ℚ`, is `x (1 - 16 x)` divided by `q`. -/
private theorem X_mul_map_unitsEquiv_mul :
    X * map (Int.castRingHom ℚ) ((modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)) =
      map (Int.castRingHom ℚ) (modularLambdaCoordinate.toPowerSeries *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)) := by
  rw [← map_X (Int.castRingHom ℚ), ← map_mul, ← mul_assoc, FormalCoordinate.X_mul_val_unitsEquiv]

/-- The binomial `n`-th root `w_n = (h / q) ^ (1 / n)` of the unit
`h / q = (x / q) (1 - 16 x) = 1 - 24 q + ⋯`, where `h = λ (1 - λ) / 16` and `x = λ / 16` is the
normalized modular lambda series `TauCeti.ModularForm.modularLambdaCoordinate`. For `n ≥ 1` it is
the unique series with constant coefficient `1` such that `q w_n ^ n = x (1 - 16 x)`
(`TauCeti.ModularForm.X_mul_pow_eq_iff_eq_modularLambdaMulOneSubUnit`); at `n = 0` it is `1`. -/
def modularLambdaMulOneSubUnit (n : ℕ) : ℚ⟦X⟧ :=
  (map (Int.castRingHom ℚ) ((modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
    (1 - 16 * modularLambdaCoordinate.toPowerSeries))).binomialPow (n : ℚ)⁻¹

/-- The root `w_n` is the binomial power of `h / q` with exponent `1 / n`. -/
theorem modularLambdaMulOneSubUnit_def (n : ℕ) :
    modularLambdaMulOneSubUnit n =
      (map (Int.castRingHom ℚ) ((modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries))).binomialPow (n : ℚ)⁻¹ := (rfl)

/-- The root `w_n` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_modularLambdaMulOneSubUnit (n : ℕ) :
    constantCoeff (modularLambdaMulOneSubUnit n) = 1 :=
  constantCoeff_binomialPow constantCoeff_map_unitsEquiv_mul _

/-- **The defining identity of the root**: `w_n ^ n = h / q`. -/
theorem modularLambdaMulOneSubUnit_pow (n : ℕ) [NeZero n] :
    modularLambdaMulOneSubUnit n ^ n =
      map (Int.castRingHom ℚ) ((modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)) := by
  rw [modularLambdaMulOneSubUnit_def]
  exact pow_binomialPow_of_nsmul_eq_one constantCoeff_map_unitsEquiv_mul (by simp [NeZero.ne n])

/-- The defining identity of the root in the form `q w_n ^ n = x (1 - 16 x)`. -/
theorem X_mul_modularLambdaMulOneSubUnit_pow (n : ℕ) [NeZero n] :
    X * modularLambdaMulOneSubUnit n ^ n =
      map (Int.castRingHom ℚ) (modularLambdaCoordinate.toPowerSeries *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)) := by
  rw [modularLambdaMulOneSubUnit_pow, X_mul_map_unitsEquiv_mul]

/-- **Uniqueness of the root**: for `n ≥ 1`, the root `w_n = (h / q) ^ (1 / n)` is the only series
with constant coefficient `1` such that `q w_n ^ n = x (1 - 16 x)`. -/
theorem X_mul_pow_eq_iff_eq_modularLambdaMulOneSubUnit (n : ℕ) [NeZero n] {u : ℚ⟦X⟧}
    (hu : constantCoeff u = 1) :
    X * u ^ n = map (Int.castRingHom ℚ) (modularLambdaCoordinate.toPowerSeries *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)) ↔
      u = modularLambdaMulOneSubUnit n := by
  rw [← X_mul_map_unitsEquiv_mul, X_mul_inj, modularLambdaMulOneSubUnit_def]
  exact pow_eq_iff_eq_binomialPow_of_nsmul_eq_one constantCoeff_map_unitsEquiv_mul hu
    (by simp [NeZero.ne n])

/-- At `n = 1` the root is the unit `h / q` itself. -/
@[simp]
theorem modularLambdaMulOneSubUnit_one :
    modularLambdaMulOneSubUnit 1 =
      map (Int.castRingHom ℚ) ((modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)) := by
  simp [modularLambdaMulOneSubUnit_def]

/-- **Compatibility of the roots**: `w_(m k) ^ k = w_m`. -/
theorem modularLambdaMulOneSubUnit_mul_pow (m k : ℕ) [NeZero k] :
    modularLambdaMulOneSubUnit (m * k) ^ k = modularLambdaMulOneSubUnit m := by
  rw [modularLambdaMulOneSubUnit_def, modularLambdaMulOneSubUnit_def,
    binomialPow_inv_natCast_mul_pow constantCoeff_map_unitsEquiv_mul m (NeZero.ne k)]

/-- The linear coefficient of `w_n = (h / q) ^ (1 / n)` is `-24 / n`. -/
@[simp]
theorem coeff_one_modularLambdaMulOneSubUnit (n : ℕ) :
    coeff 1 (modularLambdaMulOneSubUnit n) = -24 / n := by
  rw [modularLambdaMulOneSubUnit_def, coeff_one_binomialPow constantCoeff_map_unitsEquiv_mul,
    coeff_map, coeff_one_val_unitsEquiv_mul_one_sub_sixteen_mul]
  simp [field]

/-- **Integrality of the root**: for `n ≥ 1`, the root `w_n = (h / q) ^ (1 / n)` has integral
coefficients exactly when `n ∣ 24`. For `n ∣ 24` it is `P ^ (24 / n)` with `P` the integral Euler
quotient `E(q) E(q⁴) / E(q²)²`; otherwise its linear coefficient `-24 / n` is not an integer. -/
theorem forall_coeff_modularLambdaMulOneSubUnit_mem_range_iff (n : ℕ) [NeZero n] :
    (∀ k, coeff k (modularLambdaMulOneSubUnit n) ∈ (Int.castRingHom ℚ).range) ↔ n ∣ 24 := by
  -- `h / q = P ^ 24` for the integral Euler quotient `P = 1 - q + ⋯`
  obtain ⟨P, hP₀, hP⟩ : ∃ P : ℤ⟦X⟧, constantCoeff P = 1 ∧
      (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries) = P ^ 24 :=
    ⟨_, by simp [constantCoeff_invOfUnit], val_unitsEquiv_mul_one_sub_sixteen_mul⟩
  have hP₁ : coeff 1 P = -1 := by
    have h := coeff_one_val_unitsEquiv_mul_one_sub_sixteen_mul
    rw [hP, coeff_one_pow, hP₀, one_pow, mul_one] at h
    norm_num at h
    linarith
  rw [modularLambdaMulOneSubUnit_def, hP]
  exact forall_coeff_binomialPow_inv_mem_range_iff_dvd hP₀
    (by rw [hP₁]; exact isCoprime_one_right.neg_right) (NeZero.ne n) 24

/-! ### The branch of `h ^ (1 / n)` -/

/-- The normalized branch `y_n(t) = t w_n(t ^ n)` of `h ^ (1 / n)` at the cusp `∞`, where
`h = λ (1 - λ) / 16`, `t = q ^ (1 / n)` and `w_n = (h / q) ^ (1 / n)` is
`TauCeti.ModularForm.modularLambdaMulOneSubUnit n`. It is the unique series with leading term `t`
whose `n`-th power is `h(t ^ n)`
(`TauCeti.ModularForm.pow_eq_expand_iff_eq_modularLambdaMulOneSubCoordinate`). -/
def modularLambdaMulOneSubCoordinate (n : ℕ) [NeZero n] : ℚ⟦X⟧ :=
  X * expand n (NeZero.ne n) (modularLambdaMulOneSubUnit n)

/-- The branch `y_n` is `t w_n(t ^ n)`. -/
theorem modularLambdaMulOneSubCoordinate_def (n : ℕ) [NeZero n] :
    modularLambdaMulOneSubCoordinate n =
      X * expand n (NeZero.ne n) (modularLambdaMulOneSubUnit n) := (rfl)

/-- The branch `y_n` has no constant term. -/
@[simp]
theorem constantCoeff_modularLambdaMulOneSubCoordinate (n : ℕ) [NeZero n] :
    constantCoeff (modularLambdaMulOneSubCoordinate n) = 0 := by
  simp [modularLambdaMulOneSubCoordinate_def]

/-- The branch `y_n` has leading term `t`. -/
@[simp]
theorem coeff_one_modularLambdaMulOneSubCoordinate (n : ℕ) [NeZero n] :
    coeff 1 (modularLambdaMulOneSubCoordinate n) = 1 := by
  rw [modularLambdaMulOneSubCoordinate_def, coeff_succ_X_mul]
  simp

/-- **The defining identity of the branch**: `y_n(t) ^ n = h(t ^ n)`, where `h = x (1 - 16 x)`. -/
theorem modularLambdaMulOneSubCoordinate_pow (n : ℕ) [NeZero n] :
    modularLambdaMulOneSubCoordinate n ^ n =
      expand n (NeZero.ne n) (map (Int.castRingHom ℚ) (modularLambdaCoordinate.toPowerSeries *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries))) := by
  rw [modularLambdaMulOneSubCoordinate_def, X_mul_expand_pow, X_mul_modularLambdaMulOneSubUnit_pow]

/-- **Uniqueness of the branch**: among the series `y` with leading term `t`, the branch `y_n` is
the only one with `y ^ n = h(t ^ n)`. -/
theorem pow_eq_expand_iff_eq_modularLambdaMulOneSubCoordinate (n : ℕ) [NeZero n] {y : ℚ⟦X⟧}
    (hy₁ : coeff 1 y = 1) :
    y ^ n = expand n (NeZero.ne n) (map (Int.castRingHom ℚ)
        (modularLambdaCoordinate.toPowerSeries *
          (1 - 16 * modularLambdaCoordinate.toPowerSeries))) ↔
      y = modularLambdaMulOneSubCoordinate n := by
  rw [← X_mul_map_unitsEquiv_mul, modularLambdaMulOneSubCoordinate_def,
    modularLambdaMulOneSubUnit_def]
  exact pow_eq_expand_X_mul_iff_of_nsmul_eq_one constantCoeff_map_unitsEquiv_mul hy₁ (NeZero.ne n)
    (by simp [NeZero.ne n])

/-- At `n = 1` the branch is `h = x (1 - 16 x)` itself. -/
@[simp]
theorem modularLambdaMulOneSubCoordinate_one :
    modularLambdaMulOneSubCoordinate 1 =
      map (Int.castRingHom ℚ) (modularLambdaCoordinate.toPowerSeries *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)) := by
  simpa [modularLambdaMulOneSubCoordinate_def] using X_mul_modularLambdaMulOneSubUnit_pow 1

/-- **Compatibility of the branches**: `y_(m k)(t) ^ k = y_m(t ^ k)`. Both sides have leading term
`t ^ k` and `m`-th power `h(t ^ (m k))`. -/
theorem modularLambdaMulOneSubCoordinate_mul_pow (m k : ℕ) [NeZero m] [NeZero k] :
    modularLambdaMulOneSubCoordinate (m * k) ^ k =
      expand k (NeZero.ne k) (modularLambdaMulOneSubCoordinate m) := by
  rw [modularLambdaMulOneSubCoordinate_def, modularLambdaMulOneSubCoordinate_def,
    X_mul_expand_mul_pow m k (NeZero.ne m) (NeZero.ne k), modularLambdaMulOneSubUnit_mul_pow]

/-- The coefficient of `t ^ (n + 1)` in the branch `y_n` is `-24 / n`. -/
theorem coeff_succ_modularLambdaMulOneSubCoordinate (n : ℕ) [NeZero n] :
    coeff (n + 1) (modularLambdaMulOneSubCoordinate n) = -24 / n := by
  rw [modularLambdaMulOneSubCoordinate_def, coeff_succ_X_mul_expand,
    coeff_one_modularLambdaMulOneSubUnit]

/-- **Integrality of the branch**: for `n ≥ 1`, the branch `y_n` of `h ^ (1 / n)` has integral
coefficients exactly when `n ∣ 24`, the integrality of `y_n(t) = t w_n(t ^ n)` being that of
`w_n`. -/
theorem forall_coeff_modularLambdaMulOneSubCoordinate_mem_range_iff (n : ℕ) [NeZero n] :
    (∀ k, coeff k (modularLambdaMulOneSubCoordinate n) ∈ (Int.castRingHom ℚ).range) ↔ n ∣ 24 := by
  rw [modularLambdaMulOneSubCoordinate_def, forall_coeff_X_mul_mem_iff,
    forall_coeff_expand_mem_iff (NeZero.ne n),
    forall_coeff_modularLambdaMulOneSubUnit_mem_range_iff]

end TauCeti.ModularForm
