/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Catalan.FussCatalan
public import TauCeti.NumberTheory.NahmSeries.DeformedSolution

/-!
# The deformed Nahm solution in rank one

Examples in one variable `t`, over any commutative ring. The index type is `Unit`, for which
multivariate power series are power series.

* For an odd natural number `s` and `A = s` the deformed Nahm equation is `z = 1 + t z ^ s`, so that
  `z` is the generating series of the Fuss–Catalan numbers. For `A = 3` it starts
  `z = 1 + t + 3 t ^ 2 + 12 t ^ 3 + ⋯`, and the discriminant starts
  `δ = 1 - 5 t - 3 t ^ 2 - 10 t ^ 3 + ⋯`.
* For `A = -1` the exponent is negative, and the solution is the root of `z ^ 2 - z = t` with
  constant coefficient `1`.

## Main results

* `TauCeti.Examples.deformedNahmSolution_of_odd`: the Fuss–Catalan series for odd `A = s`.
* `TauCeti.Examples.X_pow_four_dvd_deformedNahmDiscriminant_three_sub`: the discriminant for `A = 3`
  modulo `t ^ 4`.
* `TauCeti.Examples.deformedNahmSolution_neg_one_sq_sub`: the quadratic equation for `A = -1`.
-/

public section

open PowerSeries

namespace TauCeti.Examples

variable {R : Type*} [CommRing R]

/-- For an odd natural number `s` the deformed Nahm solution of the `1 × 1` matrix `s` is the
generating series of the Fuss–Catalan numbers, the solution of `z = 1 + t z ^ s`. -/
theorem deformedNahmSolution_of_odd {s : ℕ} (hs : Odd s) :
    (deformedNahmSolution R (Matrix.of fun _ _ : Unit ↦ (s : ℤ)) () : R⟦X⟧) =
      fussCatalanSeries R s := by
  refine eq_fussCatalanSeries ?_
  have h := one_sub_deformedNahmSolution (R := R) (Matrix.of fun _ _ : Unit ↦ (s : ℤ)) ()
  rw [nahmSign_eq_neg_one_of_odd (by simpa using hs)] at h
  simp only [Finset.univ_unique, Finset.prod_singleton, Matrix.of_apply, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    PUnit.default_eq_unit] at h
  rw [PowerSeries.X_apply]
  linear_combination -h

/-- For `A = 3` the deformed Nahm discriminant is `1 - 5 t - 3 t ^ 2 - 10 t ^ 3` modulo `t ^ 4`. -/
theorem X_pow_four_dvd_deformedNahmDiscriminant_three_sub :
    (X : R⟦X⟧) ^ 4 ∣ deformedNahmDiscriminant R (Matrix.of fun _ _ : Unit ↦ (3 : ℤ)) -
      (1 - 5 * X - 3 * X ^ 2 - 10 * X ^ 3) := by
  set u := deformedNahmSolution R (Matrix.of fun _ _ : Unit ↦ (3 : ℤ)) () with hu
  have hz : (u : R⟦X⟧) = fussCatalanSeries R 3 :=
    deformedNahmSolution_of_odd (R := R) (s := 3) (by decide)
  have hp : (X : R⟦X⟧) ^ 4 ∣ (u : R⟦X⟧) - (1 + X + 3 * X ^ 2 + 12 * X ^ 3) := by
    rw [hz, X_pow_dvd_iff]
    intro m hm
    have h3 : (3 : R⟦X⟧) = C 3 := (map_ofNat C 3).symm
    have h12 : (12 : R⟦X⟧) = C 12 := (map_ofNat C 12).symm
    rw [h3, h12]
    interval_cases m <;>
      simp [coeff_X, coeff_one, coeff_X_pow, Nat.fussCatalan_def, Nat.choose]
  have hδ : (u : R⟦X⟧) ^ 3 * deformedNahmDiscriminant R (Matrix.of fun _ _ : Unit ↦ (3 : ℤ)) =
      3 - 2 * (u : R⟦X⟧) := by
    have hpow : u ^ (-3 : ℤ) = (u ^ 3)⁻¹ := by
      rw [zpow_neg, ← zpow_natCast u 3, Nat.cast_ofNat]
    rw [deformedNahmDiscriminant_def, nahmDiscriminant_of_unique, PUnit.default_eq_unit, ← hu,
      Matrix.of_apply, hpow, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
    push_cast
    ring
  -- It suffices to compare after multiplication by the unit `z ^ 3`, where only `z` occurs.
  rw [← (u ^ 3).isUnit.dvd_mul_left, Units.val_pow_eq_pow_val, mul_sub, hδ]
  set p : R⟦X⟧ := 1 + X + 3 * X ^ 2 + 12 * X ^ 3 with hp'
  have hsplit : 3 - 2 * (u : R⟦X⟧) - (u : R⟦X⟧) ^ 3 * (1 - 5 * X - 3 * X ^ 2 - 10 * X ^ 3) =
      (3 - 2 * p - p ^ 3 * (1 - 5 * X - 3 * X ^ 2 - 10 * X ^ 3)) - 2 * ((u : R⟦X⟧) - p) -
        ((u : R⟦X⟧) ^ 3 - p ^ 3) * (1 - 5 * X - 3 * X ^ 2 - 10 * X ^ 3) := by ring
  rw [hsplit]
  refine dvd_sub (dvd_sub ?_ (hp.mul_left 2)) ((hp.trans (sub_dvd_pow_sub_pow _ p 3)).mul_right _)
  exact ⟨233 + 546 * X + 1594 * X ^ 2 + 4536 * X ^ 3 + 7299 * X ^ 4 + 13770 * X ^ 5 +
    20088 * X ^ 6 + 18144 * X ^ 7 + 17280 * X ^ 8, by rw [hp']; ring⟩

/-- For `A = -1` the deformed Nahm solution satisfies `z ^ 2 - z = t`. -/
theorem deformedNahmSolution_neg_one_sq_sub :
    (deformedNahmSolution R (Matrix.of fun _ _ : Unit ↦ (-1 : ℤ)) () : R⟦X⟧) ^ 2 -
      (deformedNahmSolution R (Matrix.of fun _ _ : Unit ↦ (-1 : ℤ)) () : R⟦X⟧) = X := by
  set u := deformedNahmSolution R (Matrix.of fun _ _ : Unit ↦ (-1 : ℤ)) () with hu
  have h := one_sub_deformedNahmSolution (R := R) (Matrix.of fun _ _ : Unit ↦ (-1 : ℤ)) ()
  rw [nahmSign_eq_neg_one_of_odd (by simp)] at h
  simp only [Finset.univ_unique, Finset.prod_singleton, Matrix.of_apply, zpow_neg_one,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, PUnit.default_eq_unit, ← hu] at h
  rw [PowerSeries.X_apply]
  linear_combination -(u : R⟦X⟧) * h + MvPowerSeries.X () * u.mul_inv

end TauCeti.Examples
