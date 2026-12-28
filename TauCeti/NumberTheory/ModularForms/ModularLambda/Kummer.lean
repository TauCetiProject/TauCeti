/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.Coordinate
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Binomial.Integrality
import TauCeti.RingTheory.PowerSeries.Expand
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
* `TauCeti.ModularForm.modularLambdaKummerFormalCoordinate N`: the Kummer coordinate as a
  `FormalCoordinate ℚ`.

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
  rw [modularLambdaKummerUnit_def, pow_binomialPow_of_nsmul_eq_one constantCoeff_map_unitsEquiv
    (by simp [NeZero.ne N]), X_mul_map_unitsEquiv]

/-- **Uniqueness of the root**: for `N ≥ 1`, the root `w = (x / q) ^ (1 / N)` is the only series
with constant coefficient `1` such that `q w ^ N = x`. -/
theorem X_mul_pow_eq_iff_eq_modularLambdaKummerUnit (N : ℕ) [NeZero N] {u : ℚ⟦X⟧}
    (hu : constantCoeff u = 1) :
    X * u ^ N = map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries ↔
      u = modularLambdaKummerUnit N := by
  rw [← X_mul_map_unitsEquiv, X_mul_inj, modularLambdaKummerUnit_def]
  exact pow_eq_iff_eq_binomialPow_of_nsmul_eq_one constantCoeff_map_unitsEquiv hu
    (by simp [NeZero.ne N])

/-- The linear coefficient of `w = (x / q) ^ (1 / N)` is `-8 / N`. -/
@[simp]
theorem coeff_one_modularLambdaKummerUnit (N : ℕ) :
    coeff 1 (modularLambdaKummerUnit N) = -8 / N := by
  rw [modularLambdaKummerUnit_def, coeff_one_binomialPow constantCoeff_map_unitsEquiv, coeff_map,
    FormalCoordinate.coeff_val_unitsEquiv, coeff_two_modularLambdaCoordinate]
  simp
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

/-- Power series can be evaluated at the Kummer coordinate, which has no constant term. -/
theorem hasSubst_modularLambdaKummerCoordinate (N : ℕ) [NeZero N] :
    HasSubst (modularLambdaKummerCoordinate N) :=
  .of_constantCoeff_zero' (constantCoeff_modularLambdaKummerCoordinate N)

/-- The Kummer coordinate has leading term `t`. -/
@[simp]
theorem coeff_one_modularLambdaKummerCoordinate (N : ℕ) [NeZero N] :
    coeff 1 (modularLambdaKummerCoordinate N) = 1 := by
  rw [modularLambdaKummerCoordinate_def, coeff_succ_X_mul]
  simp

/-- The Kummer coordinate `x_N(t) = t + ⋯` as a formal coordinate over `ℚ`. -/
def modularLambdaKummerFormalCoordinate (N : ℕ) [NeZero N] : FormalCoordinate ℚ where
  toPowerSeries := modularLambdaKummerCoordinate N
  constantCoeff_toPowerSeries := constantCoeff_modularLambdaKummerCoordinate N
  isUnit_coeff_one := by simp

/-- The power series of the formal coordinate `x_N` is the Kummer coordinate. -/
@[simp]
theorem toPowerSeries_modularLambdaKummerFormalCoordinate (N : ℕ) [NeZero N] :
    (modularLambdaKummerFormalCoordinate N).toPowerSeries = modularLambdaKummerCoordinate N :=
  (rfl)

/-- **The Kummer equation** `x_N(t) ^ N = x(t ^ N)`. -/
theorem modularLambdaKummerCoordinate_pow (N : ℕ) [NeZero N] :
    modularLambdaKummerCoordinate N ^ N =
      expand N (NeZero.ne N) (map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries) := by
  rw [modularLambdaKummerCoordinate_def, X_mul_expand_pow, X_mul_modularLambdaKummerUnit_pow]

/-- **Uniqueness of the Kummer coordinate**: among the series `y ∈ t + t² ℚ⟦t⟧`, the Kummer
coordinate `x_N` is the only one with `y ^ N = x(t ^ N)`. The linear coefficient `1` is the
normalization: an equation `y ^ N = x(t ^ N)` already forces `y` to have no constant term. -/
theorem pow_eq_expand_iff_eq_modularLambdaKummerCoordinate (N : ℕ) [NeZero N] {y : ℚ⟦X⟧}
    (hy₁ : coeff 1 y = 1) :
    y ^ N = expand N (NeZero.ne N)
        (map (Int.castRingHom ℚ) modularLambdaCoordinate.toPowerSeries) ↔
      y = modularLambdaKummerCoordinate N := by
  rw [← X_mul_map_unitsEquiv, modularLambdaKummerCoordinate_def, modularLambdaKummerUnit_def]
  exact pow_eq_expand_X_mul_iff_of_nsmul_eq_one constantCoeff_map_unitsEquiv hy₁ (NeZero.ne N)
    (by simp [NeZero.ne N])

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
  rw [modularLambdaKummerCoordinate_def, modularLambdaKummerCoordinate_def,
    X_mul_expand_mul_pow M k (NeZero.ne M) (NeZero.ne k), modularLambdaKummerUnit_def,
    binomialPow_inv_natCast_mul_pow constantCoeff_map_unitsEquiv M (NeZero.ne k),
    ← modularLambdaKummerUnit_def]

/-- The coefficient of `t ^ (N + 1)` in the Kummer coordinate `x_N` is `-8 / N`. -/
theorem coeff_succ_modularLambdaKummerCoordinate (N : ℕ) [NeZero N] :
    coeff (N + 1) (modularLambdaKummerCoordinate N) = -8 / N := by
  rw [modularLambdaKummerCoordinate_def, coeff_succ_X_mul_expand, coeff_one_modularLambdaKummerUnit]

/-- **The Kummer coordinate has coefficients in `ℤ[1/N]`**: every coefficient of `x_N` lies in
the subring of `ℚ` generated by `1 / N`. -/
theorem coeff_modularLambdaKummerCoordinate_mem_closure (N : ℕ) [NeZero N] (n : ℕ) :
    coeff n (modularLambdaKummerCoordinate N) ∈ Subring.closure {(N : ℚ)⁻¹} := by
  rw [modularLambdaKummerCoordinate_def]
  exact forall_coeff_X_mul_mem_iff.mpr ((forall_coeff_expand_mem_iff (NeZero.ne N)).mpr
    (coeff_modularLambdaKummerUnit_mem_closure N)) n

/-- **Integrality of the Kummer coordinate**: for `N ≥ 1`, `x_N` has integral coefficients
exactly when `N ∣ 8`. For `N ∣ 8` it is `t P(t ^ N) ^ (8 / N)` with `P` the integral Euler
quotient `E(q) E(q⁴)² / E(q²)³`; otherwise its coefficient `-8 / N` of `t ^ (N + 1)` is not an
integer. -/
theorem forall_coeff_modularLambdaKummerCoordinate_mem_range_iff (N : ℕ) [NeZero N] :
    (∀ n, coeff n (modularLambdaKummerCoordinate N) ∈ (Int.castRingHom ℚ).range) ↔ N ∣ 8 := by
  -- `x / q = P ^ 8` for the integral Euler quotient `P = 1 - q + ⋯`
  obtain ⟨P, hP₀, hP⟩ : ∃ P : ℤ⟦X⟧, constantCoeff P = 1 ∧
      (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) = P ^ 8 :=
    ⟨_, by simp [constantCoeff_invOfUnit], val_unitsEquiv_modularLambdaCoordinate⟩
  have hP₁ : coeff 1 P = -1 := by
    have h := congrArg (coeff 1) hP
    rw [FormalCoordinate.coeff_val_unitsEquiv, coeff_two_modularLambdaCoordinate, coeff_one_pow,
      hP₀, one_pow, mul_one] at h
    push_cast at h
    linarith
  rw [modularLambdaKummerCoordinate_def, forall_coeff_X_mul_mem_iff,
    forall_coeff_expand_mem_iff (NeZero.ne N), modularLambdaKummerUnit_def, hP]
  exact forall_coeff_binomialPow_inv_mem_range_iff_dvd hP₀
    (by rw [hP₁]; exact isCoprime_one_right.neg_right) (NeZero.ne N) 8

end TauCeti.ModularForm
