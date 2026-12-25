/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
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
(`TauCeti.ModularForm.forall_coeff_modularLambdaMulOneSubRoot_mem_range_iff`). Whether `y_n` has
bounded denominators is decided in
`TauCeti.NumberTheory.ModularForms.UnboundedDenominators.ModularLambdaMulOneSub`.

## Main definitions

* `TauCeti.ModularForm.modularLambdaMulOneSubUnit n`: the binomial root
  `w_n = (h / q) ^ (1 / n)` of the unit `h / q = (x / q) (1 - 16 x)`.
* `TauCeti.ModularForm.modularLambdaMulOneSubRoot n`: the branch `y_n(t) = t w_n(t ^ n)` of
  `h ^ (1 / n)`.

## Main results

* `TauCeti.ModularForm.modularLambdaCoordinate_mul_one_sub_sixteen_mul`:
  `x (1 - 16 x) = q (E(q) E(q⁴) / E(q²)²)²⁴` in `ℤ⟦q⟧`.
* `TauCeti.ModularForm.X_mul_pow_eq_iff_eq_modularLambdaMulOneSubUnit`: `w_n` is the unique
  series with constant coefficient `1` such that `q w_n ^ n = x (1 - 16 x)`.
* `TauCeti.ModularForm.forall_coeff_modularLambdaMulOneSubUnit_mem_range_iff`: `w_n` has integral
  coefficients exactly when `n ∣ 24`.
* `TauCeti.ModularForm.pow_eq_expand_iff_eq_modularLambdaMulOneSubRoot`: `y_n` is the unique series
  with leading term `t` whose `n`-th power is `h(t ^ n)`.
* `TauCeti.ModularForm.forall_coeff_modularLambdaMulOneSubRoot_mem_range_iff`: `y_n` has integral
  coefficients exactly when `n ∣ 24`.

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
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [modularLambdaMulOneSubUnit_def, pow_binomialPow constantCoeff_map_unitsEquiv_mul,
    nsmul_eq_mul, mul_inv_cancel₀ hn, binomialPow_one constantCoeff_map_unitsEquiv_mul]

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
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ X_mul_modularLambdaMulOneSubUnit_pow n⟩
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← X_mul_map_unitsEquiv_mul] at h
  have h' := mul_left_cancel₀ X_ne_zero h
  rw [modularLambdaMulOneSubUnit_def, ← h', binomialPow_pow hu]
  simp [hn, binomialPow_one hu]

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
  have hk : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [modularLambdaMulOneSubUnit_def, modularLambdaMulOneSubUnit_def,
    pow_binomialPow constantCoeff_map_unitsEquiv_mul, nsmul_eq_mul, Nat.cast_mul, mul_inv,
    mul_comm (k : ℚ), mul_assoc, inv_mul_cancel₀ hk, mul_one]

/-- The linear coefficient of `w_n = (h / q) ^ (1 / n)` is `-24 / n`. -/
@[simp]
theorem coeff_one_modularLambdaMulOneSubUnit (n : ℕ) :
    coeff 1 (modularLambdaMulOneSubUnit n) = -24 / n := by
  rw [modularLambdaMulOneSubUnit_def, coeff_one_binomialPow constantCoeff_map_unitsEquiv_mul,
    coeff_map, coeff_one_mul]
  simp [FormalCoordinate.coeff_val_unitsEquiv, FormalCoordinate.constantCoeff_val_unitsEquiv,
    map_ofNat]
  ring

/-- **Integrality of the root**: for `n ≥ 1`, the root `w_n = (h / q) ^ (1 / n)` has integral
coefficients exactly when `n ∣ 24`. For `n ∣ 24` it is `P ^ (24 / n)` with `P` the integral Euler
quotient `E(q) E(q⁴) / E(q²)²`; otherwise its linear coefficient `-24 / n` is not an integer. -/
theorem forall_coeff_modularLambdaMulOneSubUnit_mem_range_iff (n : ℕ) [NeZero n] :
    (∀ k, coeff k (modularLambdaMulOneSubUnit n) ∈ (Int.castRingHom ℚ).range) ↔ n ∣ 24 := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h 1
    rw [coeff_one_modularLambdaMulOneSubUnit, eq_div_iff hn, eq_intCast] at ha
    have h24 : a * n = -24 := by exact_mod_cast ha
    exact Int.natCast_dvd_natCast.mp ⟨-a, by push_cast; linarith⟩
  · -- `h / q = P ^ 24` for the integral Euler quotient `P`, which has constant coefficient `1`
    obtain ⟨P, hP₀, hP⟩ : ∃ P : ℤ⟦X⟧, constantCoeff P = 1 ∧
        (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
          (1 - 16 * modularLambdaCoordinate.toPowerSeries) = P ^ 24 :=
      ⟨_, by simp [constantCoeff_invOfUnit], val_unitsEquiv_mul_one_sub_sixteen_mul⟩
    -- the integral series `P ^ k` is the root `w_n`
    have hroot : map (Int.castRingHom ℚ) (P ^ k) = modularLambdaMulOneSubUnit n := by
      refine (X_mul_pow_eq_iff_eq_modularLambdaMulOneSubUnit n (by simp [hP₀])).mp ?_
      rw [← map_pow, ← pow_mul, mul_comm k n, ← hk, ← hP, X_mul_map_unitsEquiv_mul]
    rw [← mem_map_range, ← hroot]
    exact RingHom.mem_range_self _ _

/-! ### The branch of `h ^ (1 / n)` -/

/-- The normalized branch `y_n(t) = t w_n(t ^ n)` of `h ^ (1 / n)` at the cusp `∞`, where
`h = λ (1 - λ) / 16`, `t = q ^ (1 / n)` and `w_n = (h / q) ^ (1 / n)` is
`TauCeti.ModularForm.modularLambdaMulOneSubUnit n`. It is the unique series with leading term `t`
whose `n`-th power is `h(t ^ n)`
(`TauCeti.ModularForm.pow_eq_expand_iff_eq_modularLambdaMulOneSubRoot`). -/
def modularLambdaMulOneSubRoot (n : ℕ) [NeZero n] : ℚ⟦X⟧ :=
  X * expand n (NeZero.ne n) (modularLambdaMulOneSubUnit n)

/-- The branch `y_n` is `t w_n(t ^ n)`. -/
theorem modularLambdaMulOneSubRoot_def (n : ℕ) [NeZero n] :
    modularLambdaMulOneSubRoot n = X * expand n (NeZero.ne n) (modularLambdaMulOneSubUnit n) :=
  (rfl)

/-- The branch `y_n` has no constant term. -/
@[simp]
theorem constantCoeff_modularLambdaMulOneSubRoot (n : ℕ) [NeZero n] :
    constantCoeff (modularLambdaMulOneSubRoot n) = 0 := by
  simp [modularLambdaMulOneSubRoot_def]

/-- The branch `y_n` has leading term `t`. -/
@[simp]
theorem coeff_one_modularLambdaMulOneSubRoot (n : ℕ) [NeZero n] :
    coeff 1 (modularLambdaMulOneSubRoot n) = 1 := by
  rw [modularLambdaMulOneSubRoot_def, coeff_succ_X_mul]
  simp

/-- **The defining identity of the branch**: `y_n(t) ^ n = h(t ^ n)`, where `h = x (1 - 16 x)`. -/
theorem modularLambdaMulOneSubRoot_pow (n : ℕ) [NeZero n] :
    modularLambdaMulOneSubRoot n ^ n =
      expand n (NeZero.ne n) (map (Int.castRingHom ℚ) (modularLambdaCoordinate.toPowerSeries *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries))) := by
  rw [← X_mul_modularLambdaMulOneSubUnit_pow n, map_mul, expand_X, map_pow,
    modularLambdaMulOneSubRoot_def, mul_pow]

/-- **Uniqueness of the branch**: among the series `y` with leading term `t`, the branch `y_n` is
the only one with `y ^ n = h(t ^ n)`. -/
theorem pow_eq_expand_iff_eq_modularLambdaMulOneSubRoot (n : ℕ) [NeZero n] {y : ℚ⟦X⟧}
    (hy₁ : coeff 1 y = 1) :
    y ^ n = expand n (NeZero.ne n) (map (Int.castRingHom ℚ)
        (modularLambdaCoordinate.toPowerSeries *
          (1 - 16 * modularLambdaCoordinate.toPowerSeries))) ↔
      y = modularLambdaMulOneSubRoot n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ modularLambdaMulOneSubRoot_pow n⟩
  have hy₀ : constantCoeff y = 0 := by
    have h0 := congrArg constantCoeff h
    rw [map_pow, constantCoeff_expand, constantCoeff_map, map_mul,
      FormalCoordinate.constantCoeff_toPowerSeries, zero_mul, map_zero] at h0
    exact pow_eq_zero_iff (NeZero.ne n) |>.mp h0
  -- write `y = t u` with `u(0) = 1`, and compare `u ^ n` with `h(t ^ n) / t ^ n = w_n(t ^ n) ^ n`
  set u : ℚ⟦X⟧ := mk fun k ↦ coeff (k + 1) y
  have hyu : y = X * u := by simpa [hy₀] using eq_X_mul_shift_add_const y
  have hu : constantCoeff u = 1 := by simp [u, hy₁]
  rw [← X_mul_modularLambdaMulOneSubUnit_pow n, map_mul, expand_X, map_pow, hyu, mul_pow] at h
  have hpow := mul_left_cancel₀ (pow_ne_zero n X_ne_zero) h
  rw [← binomialPow_natCast (R := ℚ) hu,
    ← binomialPow_natCast (R := ℚ) (by simp : constantCoeff (expand n (NeZero.ne n)
      (modularLambdaMulOneSubUnit n)) = 1)] at hpow
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hinj := (binomialPow_left_inj hu (by simp) (Units.mk0 (n : ℚ) hn)).mp hpow
  rw [hyu, hinj, modularLambdaMulOneSubRoot_def]

/-- At `n = 1` the branch is `h = x (1 - 16 x)` itself. -/
@[simp]
theorem modularLambdaMulOneSubRoot_one :
    modularLambdaMulOneSubRoot 1 =
      map (Int.castRingHom ℚ) (modularLambdaCoordinate.toPowerSeries *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)) := by
  simpa [modularLambdaMulOneSubRoot_def] using X_mul_modularLambdaMulOneSubUnit_pow 1

/-- The coefficient of `t ^ (n + 1)` in the branch `y_n` is `-24 / n`. -/
theorem coeff_succ_modularLambdaMulOneSubRoot (n : ℕ) [NeZero n] :
    coeff (n + 1) (modularLambdaMulOneSubRoot n) = -24 / n := by
  rw [modularLambdaMulOneSubRoot_def, coeff_succ_X_mul]
  simpa using coeff_expand_mul (p := n) (hp := NeZero.ne n) (φ := modularLambdaMulOneSubUnit n) 1

/-- **Integrality of the branch**: for `n ≥ 1`, the branch `y_n` of `h ^ (1 / n)` has integral
coefficients exactly when `n ∣ 24`, the integrality of `y_n(t) = t w_n(t ^ n)` being that of
`w_n`. -/
theorem forall_coeff_modularLambdaMulOneSubRoot_mem_range_iff (n : ℕ) [NeZero n] :
    (∀ k, coeff k (modularLambdaMulOneSubRoot n) ∈ (Int.castRingHom ℚ).range) ↔ n ∣ 24 := by
  rw [← forall_coeff_modularLambdaMulOneSubUnit_mem_range_iff,
    ← forall_coeff_expand_mem_iff (NeZero.ne n) (φ := modularLambdaMulOneSubUnit n)]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · simpa [modularLambdaMulOneSubRoot_def, coeff_succ_X_mul] using h (k + 1)
  · rcases k with _ | k
    · simp
    · rw [modularLambdaMulOneSubRoot_def, coeff_succ_X_mul]
      exact h k

end TauCeti.ModularForm
