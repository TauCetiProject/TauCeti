/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.DeformedSolution

/-!
# The deformed Nahm solution for `A = 3` and `A = -1`

Two examples in one variable `t = X 0`, over any commutative ring.

* For `A = 3` the deformed Nahm equation is `1 - z = -t z ^ 3`. Its solution starts
  `z = 1 + t + 3 t ^ 2 + 12 t ^ 3 + ⋯` and the discriminant starts
  `δ = 1 - 5 t - 3 t ^ 2 - 10 t ^ 3 + ⋯`. The coefficient `3` of `t ^ 2` shows that the factor `z` of
  the exponent `3` is not counted twice, and the sign of `t` that the equation is the signed one.
* For `A = -1` the exponent is negative, and the solution is the root of `z ^ 2 - z = t` with
  constant coefficient `1`.

## Main results

* `TauCeti.Examples.X_pow_four_dvd_deformedNahmSolution_three_sub`,
  `TauCeti.Examples.X_pow_four_dvd_deformedNahmDiscriminant_three_sub`: the solution and the
  discriminant for `A = 3` modulo `t ^ 4`.
* `TauCeti.Examples.deformedNahmSolution_neg_one_sq_sub`: the quadratic equation for `A = -1`.
-/

public section

open MvPowerSeries

namespace TauCeti.Examples

variable {R : Type*} [CommRing R]

/-- For `A = 3` the deformed Nahm solution satisfies `z = 1 + t z ^ 3`. -/
private theorem deformedNahmSolution_three_eq :
    (deformedNahmSolution R !![(3 : ℤ)] 0 : MvPowerSeries (Fin 1) R) =
      1 + X 0 * (deformedNahmSolution R !![(3 : ℤ)] 0 : MvPowerSeries (Fin 1) R) ^ 3 := by
  have h := one_sub_deformedNahmSolution (R := R) !![(3 : ℤ)] 0
  have hsign : nahmSign !![(3 : ℤ)] 0 = -1 := nahmSign_eq_neg_one_of_odd (by decide)
  have hpow (u : (MvPowerSeries (Fin 1) R)ˣ) : u ^ (3 : ℤ) = u ^ 3 := zpow_natCast u 3
  simp only [hsign, Fin.prod_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    hpow, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
  linear_combination -h

/-- For `A = 3` the deformed Nahm solution is `1 + t + 3 t ^ 2 + 12 t ^ 3` modulo `t ^ 4`. -/
theorem X_pow_four_dvd_deformedNahmSolution_three_sub :
    (X 0 : MvPowerSeries (Fin 1) R) ^ 4 ∣
      (deformedNahmSolution R !![(3 : ℤ)] 0 : MvPowerSeries (Fin 1) R) -
        (1 + X 0 + 3 * X 0 ^ 2 + 12 * X 0 ^ 3) := by
  have h := deformedNahmSolution_three_eq (R := R)
  set z := (deformedNahmSolution R !![(3 : ℤ)] 0 : MvPowerSeries (Fin 1) R)
  set t := (X 0 : MvPowerSeries (Fin 1) R)
  -- An approximation `p` modulo `t ^ n` gives the approximation `1 + t p ^ 3` modulo `t ^ (n + 1)`.
  have step {n : ℕ} {p q : MvPowerSeries (Fin 1) R} (hp : t ^ n ∣ z - p)
      (hq : t ^ (n + 1) ∣ 1 + t * p ^ 3 - q) : t ^ (n + 1) ∣ z - q := by
    have hz : z - q = t * (z ^ 3 - p ^ 3) + (1 + t * p ^ 3 - q) := by linear_combination h
    rw [hz]
    refine dvd_add ?_ hq
    rw [pow_succ']
    exact mul_dvd_mul_left t (hp.trans (sub_dvd_pow_sub_pow z p 3))
  have h1 : t ^ 1 ∣ z - 1 := step (n := 0) (p := 0) (by simp) (by simp)
  have h2 : t ^ 2 ∣ z - (1 + t) := step h1 (by simp)
  have h3 : t ^ 3 ∣ z - (1 + t + 3 * t ^ 2) := step h2 ⟨3 + t, by ring⟩
  exact step h3 ⟨19 + 36 * t + 27 * t ^ 2 + 27 * t ^ 3, by ring⟩

/-- For `A = 3` the deformed Nahm discriminant is `1 - 5 t - 3 t ^ 2 - 10 t ^ 3` modulo `t ^ 4`. -/
theorem X_pow_four_dvd_deformedNahmDiscriminant_three_sub :
    (X 0 : MvPowerSeries (Fin 1) R) ^ 4 ∣
      deformedNahmDiscriminant R !![(3 : ℤ)] - (1 - 5 * X 0 - 3 * X 0 ^ 2 - 10 * X 0 ^ 3) := by
  have hp := X_pow_four_dvd_deformedNahmSolution_three_sub (R := R)
  have hδ : (deformedNahmSolution R !![(3 : ℤ)] 0 : MvPowerSeries (Fin 1) R) ^ 3 *
      deformedNahmDiscriminant R !![(3 : ℤ)] =
        3 - 2 * (deformedNahmSolution R !![(3 : ℤ)] 0 : MvPowerSeries (Fin 1) R) := by
    have hpow (u : (MvPowerSeries (Fin 1) R)ˣ) : u ^ (-3 : ℤ) = (u ^ 3)⁻¹ := by
      rw [zpow_neg, ← zpow_natCast u 3, Nat.cast_ofNat]
    rw [deformedNahmDiscriminant_def, nahmDiscriminant_of_unique, Fin.default_eq_zero]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, hpow]
    rw [← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
    push_cast
    ring
  -- It suffices to compare after multiplication by the unit `z ^ 3`, where only `z` occurs.
  rw [← ((deformedNahmSolution R !![(3 : ℤ)] 0) ^ 3).isUnit.dvd_mul_left,
    Units.val_pow_eq_pow_val, mul_sub, hδ]
  set z := (deformedNahmSolution R !![(3 : ℤ)] 0 : MvPowerSeries (Fin 1) R)
  set t := (X 0 : MvPowerSeries (Fin 1) R)
  set p := 1 + t + 3 * t ^ 2 + 12 * t ^ 3 with hp'
  have hz : 3 - 2 * z - z ^ 3 * (1 - 5 * t - 3 * t ^ 2 - 10 * t ^ 3) =
      (3 - 2 * p - p ^ 3 * (1 - 5 * t - 3 * t ^ 2 - 10 * t ^ 3)) - 2 * (z - p) -
        (z ^ 3 - p ^ 3) * (1 - 5 * t - 3 * t ^ 2 - 10 * t ^ 3) := by ring
  rw [hz]
  refine dvd_sub (dvd_sub ?_ (hp.mul_left 2)) ((hp.trans (sub_dvd_pow_sub_pow z p 3)).mul_right _)
  exact ⟨233 + 546 * t + 1594 * t ^ 2 + 4536 * t ^ 3 + 7299 * t ^ 4 + 13770 * t ^ 5 +
    20088 * t ^ 6 + 18144 * t ^ 7 + 17280 * t ^ 8, by rw [hp']; ring⟩

/-- For `A = -1` the deformed Nahm solution satisfies `z ^ 2 - z = t`. -/
theorem deformedNahmSolution_neg_one_sq_sub :
    (deformedNahmSolution R !![(-1 : ℤ)] 0 : MvPowerSeries (Fin 1) R) ^ 2 -
      (deformedNahmSolution R !![(-1 : ℤ)] 0 : MvPowerSeries (Fin 1) R) = X 0 := by
  have h := one_sub_deformedNahmSolution (R := R) !![(-1 : ℤ)] 0
  have hsign : nahmSign !![(-1 : ℤ)] 0 = -1 := nahmSign_eq_neg_one_of_odd (by decide)
  simp only [hsign, Fin.prod_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    zpow_neg_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
  have hinv := (deformedNahmSolution R !![(-1 : ℤ)] 0).mul_inv
  linear_combination
    -(deformedNahmSolution R !![(-1 : ℤ)] 0 : MvPowerSeries (Fin 1) R) * h + X 0 * hinv

end TauCeti.Examples
