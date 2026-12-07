/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.Coordinate
public import TauCeti.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# The normalized Kummer coordinate of the modular lambda function

Let `x = λ / 16 = q - 8 q² + ⋯ ∈ q + q² ℤ⟦q⟧` be the normalized modular lambda series
(`TauCeti.ModularForm.modularLambdaCoordinate`), and for `N ≥ 1` put `t = q ^ (1 / N)`. The
normalized Kummer coordinate is the unique series `x_N ∈ t + t² ℚ⟦t⟧` with
`x_N(t) ^ N = x(t ^ N)`. It is `x_N(t) = t w(t ^ N)`, where `w = (x / q) ^ (1 / N)` is the
binomial `N`-th root of the unit `x / q = 1 - 8 q + ⋯`.

The normalization by `16` is what makes this possible over `ℚ`: an `N`-th root of `λ` itself
would have leading coefficient `16 ^ (1 / N)`, irrational for `N = 3`. The coefficients of `x_N`
lie in `ℤ[1/N]`, because `N` is invertible there, but `x_N` need not be integral: its coefficient
of `t ^ (N + 1)` is `-8 / N`, so `x_N` is integral exactly when `N ∣ 8`. For `N ∣ 8`, the unit
`x / q = (E(q) E(q⁴)² / E(q²)³)⁸` is an `N`-th power of an integral series, `E` being Euler's
function. For example `x₂ = t - 4 t³ + ⋯` is integral, while `x₃ = t - (8/3) t⁴ + ⋯` and
`x₁₆ = t - (1/2) t¹⁷ + ⋯` are not.

These roots are compatible: for `M, k ≥ 1`, `x_(M k)(t) ^ k = x_M(t ^ k)`. The coordinate `x_N` is
the variable in which the bounded-denominator functions of level `2N` are compared with
rational functions of `λ`.

## Main definitions

* `TauCeti.ModularForm.modularLambdaKummerUnit N`: the binomial root `w = (x / q) ^ (1 / N)`.
* `TauCeti.ModularForm.modularLambdaKummerCoordinate N`: the Kummer coordinate
  `x_N(t) = t w(t ^ N)`.

## Main results

* `TauCeti.ModularForm.X_mul_pow_eq_iff_eq_modularLambdaKummerUnit`: `w` is the unique series
  with constant coefficient `1` and `q w ^ N = x`.
* `TauCeti.ModularForm.modularLambdaKummerCoordinate_pow`: `x_N(t) ^ N = x(t ^ N)`.
* `TauCeti.ModularForm.pow_eq_expand_iff_eq_modularLambdaKummerCoordinate`: `x_N` is the unique
  series with leading term `t` whose `N`-th power is `x(t ^ N)`.
* `TauCeti.ModularForm.modularLambdaKummerCoordinate_one`: `x₁ = x`.
* `TauCeti.ModularForm.modularLambdaKummerCoordinate_mul_pow`: `x_(M k)(t) ^ k = x_M(t ^ k)`.
* `TauCeti.ModularForm.coeff_succ_modularLambdaKummerCoordinate`: the coefficient of
  `t ^ (N + 1)` in `x_N` is `-8 / N`.
* `TauCeti.ModularForm.coeff_modularLambdaKummerCoordinate_mem_closure`: the coefficients of
  `x_N` lie in `ℤ[1/N]`.
* `TauCeti.ModularForm.forall_coeff_modularLambdaKummerCoordinate_mem_range_iff`: `x_N` has
  integral coefficients exactly when `N ∣ 8`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), (3.0.2) and the proof of Proposition 3.0.1.
-/

public noncomputable section

open PowerSeries

namespace TauCeti.ModularForm

/-! ### The binomial root of `x / q` -/

/-- The binomial `N`-th root `w = (x / q) ^ (1 / N)` of the unit `x / q = 1 - 8 q + ⋯`, where
`x = λ / 16` is the normalized modular lambda series `TauCeti.ModularForm.modularLambdaCoordinate`.
For `N ≥ 1` it is the unique series with constant coefficient `1` such that `q w ^ N = x`
(`TauCeti.ModularForm.X_mul_pow_eq_iff_eq_modularLambdaKummerUnit`); at `N = 0` it is `1`. -/
def modularLambdaKummerUnit (N : ℕ) : ℚ⟦X⟧ :=
  (map (Int.castRingHom ℚ) (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧)).binomialPow (N : ℚ)⁻¹

/-- The root `w` is the binomial power of `x / q` with exponent `1 / N`. -/
theorem modularLambdaKummerUnit_def (N : ℕ) :
    modularLambdaKummerUnit N =
      (map (Int.castRingHom ℚ) (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧)).binomialPow
        (N : ℚ)⁻¹ := (rfl)

/-- The unit `x / q`, read over `ℚ`, has constant coefficient `1`. -/
private theorem constantCoeff_map_unitsEquiv :
    constantCoeff (map (Int.castRingHom ℚ) (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧)) = 1 := by
  simp

/-- The unit `x / q`, read over `ℚ`, is `x` divided by `q`. -/
private theorem X_mul_map_unitsEquiv :
    X * map (Int.castRingHom ℚ) (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) =
      map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries := by
  rw [← FormalCoordinate.X_mul_val_unitsEquiv, map_mul, map_X]

/-- The root `w = (x / q) ^ (1 / N)` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_modularLambdaKummerUnit (N : ℕ) :
    constantCoeff (modularLambdaKummerUnit N) = 1 :=
  constantCoeff_binomialPow constantCoeff_map_unitsEquiv _

/-- **The defining identity of the root**: `q w ^ N = x`. -/
theorem X_mul_modularLambdaKummerUnit_pow (N : ℕ) [NeZero N] :
    X * modularLambdaKummerUnit N ^ N =
      map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← binomialPow_natCast (R := ℚ) (constantCoeff_modularLambdaKummerUnit N),
    modularLambdaKummerUnit_def, binomialPow_binomialPow constantCoeff_map_unitsEquiv,
    inv_mul_cancel₀ hN, binomialPow_one constantCoeff_map_unitsEquiv, X_mul_map_unitsEquiv]

/-- **Uniqueness of the root**: for `N ≥ 1`, the root `w = (x / q) ^ (1 / N)` is the only series
with constant coefficient `1` such that `q w ^ N = x`. -/
theorem X_mul_pow_eq_iff_eq_modularLambdaKummerUnit (N : ℕ) [NeZero N] {u : ℚ⟦X⟧}
    (hu : constantCoeff u = 1) :
    X * u ^ N = map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries ↔
      u = modularLambdaKummerUnit N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ X_mul_modularLambdaKummerUnit_pow N⟩
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← X_mul_map_unitsEquiv] at h
  have h' := mul_left_cancel₀ X_ne_zero h
  rw [modularLambdaKummerUnit_def, ← h', ← binomialPow_natCast (R := ℚ) hu,
    binomialPow_binomialPow hu, mul_inv_cancel₀ hN, binomialPow_one hu]

/-- The linear coefficient of `w = (x / q) ^ (1 / N)` is `-8 / N`. -/
@[simp]
theorem coeff_one_modularLambdaKummerUnit (N : ℕ) :
    coeff 1 (modularLambdaKummerUnit N) = -8 / N := by
  rw [modularLambdaKummerUnit_def, coeff_one_binomialPow constantCoeff_map_unitsEquiv, coeff_map,
    FormalCoordinate.coeff_val_unitsEquiv, coeff_two_modularLambdaCoordinate, smul_eq_mul,
    map_neg, map_ofNat]
  ring

/-- **The root has coefficients in `ℤ[1/N]`**: every coefficient of `(x / q) ^ (1 / N)` lies in
the subring of `ℚ` generated by `1 / N`. -/
theorem coeff_modularLambdaKummerUnit_mem_closure (N n : ℕ) :
    coeff n (modularLambdaKummerUnit N) ∈ Subring.closure {(N : ℚ)⁻¹} := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [modularLambdaKummerUnit_def, Nat.cast_zero, inv_zero, binomialPow_zero, coeff_one]
    split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  have : NeZero N := ⟨hN⟩
  refine coeff_mem_of_coeff_pow_mem (constantCoeff_modularLambdaKummerUnit N)
    (Subring.subset_closure rfl) (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)) (fun k ↦ ?_) n
  have h := congrArg (coeff (k + 1)) (X_mul_modularLambdaKummerUnit_pow N)
  rw [coeff_succ_X_mul, coeff_map] at h
  rw [h]
  exact intCast_mem _ _

/-! ### The Kummer coordinate -/

/-- The **normalized Kummer coordinate** `x_N(t) = t w(t ^ N)` with `w = (x / q) ^ (1 / N)`
(`TauCeti.ModularForm.modularLambdaKummerUnit`), where `x = λ / 16` is the normalized modular
lambda series. It is the unique series with leading term `t` whose `N`-th power is `x(t ^ N)`
(`TauCeti.ModularForm.pow_eq_expand_iff_eq_modularLambdaKummerCoordinate`). -/
def modularLambdaKummerCoordinate (N : ℕ) [NeZero N] : ℚ⟦X⟧ :=
  X * expand N (NeZero.ne N) (modularLambdaKummerUnit N)

/-- The Kummer coordinate is `t w(t ^ N)`. -/
theorem modularLambdaKummerCoordinate_def (N : ℕ) [NeZero N] :
    modularLambdaKummerCoordinate N = X * expand N (NeZero.ne N) (modularLambdaKummerUnit N) :=
  (rfl)

/-- The Kummer coordinate has no constant term. -/
@[simp]
theorem constantCoeff_modularLambdaKummerCoordinate (N : ℕ) [NeZero N] :
    constantCoeff (modularLambdaKummerCoordinate N) = 0 := by
  simp [modularLambdaKummerCoordinate_def]

/-- The Kummer coordinate has leading term `t`. -/
@[simp]
theorem coeff_one_modularLambdaKummerCoordinate (N : ℕ) [NeZero N] :
    coeff 1 (modularLambdaKummerCoordinate N) = 1 := by
  rw [modularLambdaKummerCoordinate_def, coeff_succ_X_mul]
  simp

/-- **The Kummer equation** `x_N(t) ^ N = x(t ^ N)`. -/
theorem modularLambdaKummerCoordinate_pow (N : ℕ) [NeZero N] :
    modularLambdaKummerCoordinate N ^ N =
      expand N (NeZero.ne N) (map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries) := by
  rw [← X_mul_modularLambdaKummerUnit_pow N, map_mul, expand_X, map_pow,
    modularLambdaKummerCoordinate_def, mul_pow]

/-- **Uniqueness of the Kummer coordinate**: among the series `y ∈ t + t² ℚ⟦t⟧`, the Kummer
coordinate `x_N` is the only one with `y ^ N = x(t ^ N)`. The linear coefficient `1` is the
normalization: an equation `y ^ N = x(t ^ N)` already forces `y` to have no constant term. -/
theorem pow_eq_expand_iff_eq_modularLambdaKummerCoordinate (N : ℕ) [NeZero N] {y : ℚ⟦X⟧}
    (hy₁ : coeff 1 y = 1) :
    y ^ N = expand N (NeZero.ne N)
        (map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries) ↔
      y = modularLambdaKummerCoordinate N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ modularLambdaKummerCoordinate_pow N⟩
  have hy₀ : constantCoeff y = 0 := by
    have h0 := congrArg constantCoeff h
    rw [map_pow, constantCoeff_expand, constantCoeff_map,
      FormalCoordinate.constantCoeff_toPowerSeries, map_zero] at h0
    exact pow_eq_zero_iff (NeZero.ne N) |>.mp h0
  -- write `y = t u` with `u(0) = 1`, and compare `u ^ N` with `x(t ^ N) / t ^ N = w(t ^ N) ^ N`
  set u : ℚ⟦X⟧ := mk fun n ↦ coeff (n + 1) y
  have hyu : y = X * u := by simpa [hy₀] using eq_X_mul_shift_add_const y
  have hu : constantCoeff u = 1 := by simp [u, hy₁]
  have hw := X_mul_modularLambdaKummerUnit_pow N
  rw [← hw, map_mul, expand_X, map_pow, hyu, mul_pow] at h
  have hpow := mul_left_cancel₀ (pow_ne_zero N X_ne_zero) h
  rw [← binomialPow_natCast (R := ℚ) hu,
    ← binomialPow_natCast (R := ℚ) (by simp : constantCoeff (expand N (NeZero.ne N)
      (modularLambdaKummerUnit N)) = 1)] at hpow
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinj := (binomialPow_left_inj hu (by simp) (Units.mk0 (N : ℚ) hN)).mp hpow
  rw [hyu, hinj, modularLambdaKummerCoordinate_def]

/-- At `N = 1` the Kummer coordinate is the normalized lambda series itself: `x₁ = x`. -/
@[simp]
theorem modularLambdaKummerCoordinate_one :
    modularLambdaKummerCoordinate 1 =
      map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries := by
  simpa [modularLambdaKummerCoordinate_def] using X_mul_modularLambdaKummerUnit_pow 1

/-- **Compatibility of the Kummer coordinates**: `x_(M k)(t) ^ k = x_M(t ^ k)`. Both sides have
leading term `t ^ k` and `M`-th power `x(t ^ (M k))`. -/
theorem modularLambdaKummerCoordinate_mul_pow (M k : ℕ) [NeZero M] [NeZero k] :
    modularLambdaKummerCoordinate (M * k) ^ k =
      expand k (NeZero.ne k) (modularLambdaKummerCoordinate M) := by
  have hk : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  -- the roots satisfy `w_(M k) ^ k = w_M`
  have hroot : modularLambdaKummerUnit (M * k) ^ k = modularLambdaKummerUnit M := by
    rw [← binomialPow_natCast (R := ℚ) (constantCoeff_modularLambdaKummerUnit _),
      modularLambdaKummerUnit_def, modularLambdaKummerUnit_def,
      binomialPow_binomialPow constantCoeff_map_unitsEquiv, Nat.cast_mul, mul_inv,
      mul_assoc, inv_mul_cancel₀ hk, mul_one]
  rw [modularLambdaKummerCoordinate_def, modularLambdaKummerCoordinate_def, mul_pow, map_mul,
    expand_X, ← map_pow, hroot, ← expand_mul]
  -- the two expansions differ only in the order of the factors of their exponent
  have hexp : ∀ {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0), a = b →
      expand a ha (R := ℚ) = expand b hb := by
    rintro a b ha hb rfl
    rfl
  rw [hexp _ _ (mul_comm M k)]

/-- The coefficient of `t ^ (N + 1)` in the Kummer coordinate `x_N` is `-8 / N`. -/
theorem coeff_succ_modularLambdaKummerCoordinate (N : ℕ) [NeZero N] :
    coeff (N + 1) (modularLambdaKummerCoordinate N) = -8 / N := by
  rw [modularLambdaKummerCoordinate_def, coeff_succ_X_mul]
  simpa using coeff_expand_mul (p := N) (hp := NeZero.ne N) (φ := modularLambdaKummerUnit N) 1

/-- **The Kummer coordinate has coefficients in `ℤ[1/N]`**: every coefficient of `x_N` lies in
the subring of `ℚ` generated by `1 / N`. -/
theorem coeff_modularLambdaKummerCoordinate_mem_closure (N : ℕ) [NeZero N] (n : ℕ) :
    coeff n (modularLambdaKummerCoordinate N) ∈ Subring.closure {(N : ℚ)⁻¹} := by
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_modularLambdaKummerCoordinate]
    exact Subring.zero_mem _
  rw [modularLambdaKummerCoordinate_def, coeff_succ_X_mul]
  exact (forall_coeff_expand_mem_iff (NeZero.ne N)).mpr
    (coeff_modularLambdaKummerUnit_mem_closure N) n

/-- The unit `x / q` is the eighth power of the Euler quotient `E(q) E(q⁴)² / E(q²)³`, a series
with constant coefficient `1`. -/
private theorem exists_val_unitsEquiv_eq_pow_eight :
    ∃ P : ℤ⟦X⟧, constantCoeff P = 1 ∧ (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) = P ^ 8 := by
  refine ⟨pentagonalSeries ℤ * ((pentagonalSeries ℤ).expand 4 (by decide)) ^ 2 *
    ((pentagonalSeries ℤ).expand 2 two_ne_zero).invOfUnit 1 ^ 3, by
      simp [constantCoeff_invOfUnit], mul_left_cancel₀ X_ne_zero ?_⟩
  rw [FormalCoordinate.X_mul_val_unitsEquiv, modularLambdaCoordinate_toPowerSeries]

/-- **Integrality of the Kummer coordinate**: for `N ≥ 1`, `x_N` has integral coefficients
exactly when `N ∣ 8`. For `N ∣ 8` it is `t P(t ^ N) ^ (8 / N)` with `P` the integral Euler
quotient `E(q) E(q⁴)² / E(q²)³`; otherwise its coefficient `-8 / N` of `t ^ (N + 1)` is not an
integer. -/
theorem forall_coeff_modularLambdaKummerCoordinate_mem_range_iff (N : ℕ) [NeZero N] :
    (∀ n, coeff n (modularLambdaKummerCoordinate N) ∈ (Int.castRingHom ℚ).range) ↔ N ∣ 8 := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h (N + 1)
    rw [coeff_succ_modularLambdaKummerCoordinate, eq_div_iff hN, eq_intCast] at ha
    have h8 : ((-a * N : ℤ) : ℚ) = ((8 : ℤ) : ℚ) := by push_cast; linarith
    rw [Int.cast_inj] at h8
    exact Int.natCast_dvd_natCast.mp ⟨-a, by push_cast; linarith⟩
  · obtain ⟨P, hP₀, hP⟩ := exists_val_unitsEquiv_eq_pow_eight
    -- the integral series `P ^ k` is the root `w = (x / q) ^ (1 / N)`
    have hroot : map (Int.castRingHom ℚ) (P ^ k) = modularLambdaKummerUnit N := by
      refine (X_mul_pow_eq_iff_eq_modularLambdaKummerUnit N (by simp [hP₀])).mp ?_
      rw [← map_pow, ← pow_mul, mul_comm k N, ← hk, ← hP, X_mul_map_unitsEquiv]
    rw [← mem_map_range, modularLambdaKummerCoordinate_def, ← hroot, ← map_expand,
      ← map_X (Int.castRingHom ℚ), ← map_mul]
    exact RingHom.mem_range_self _ _

end TauCeti.ModularForm
