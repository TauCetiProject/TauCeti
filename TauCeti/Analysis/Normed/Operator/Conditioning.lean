/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Units

/-!
# Inverse perturbation bounds

`NormedRing.norm_sub_inverse_le_of_norm_mul_lt_one` controls the change of an inverse under an
additive perturbation, in particular in operator algebras with summable geometric series. It
combines `Units.add`, `Ring.inverse_sub_inverse`, and `NormedRing.norm_inverse_add_le`.
-/

public section

namespace NormedRing

/-- In a normed ring with summable geometric series, perturbing a unit `u` by `t` changes its
inverse by at most `‖u⁻¹‖² * ‖t‖ / (1 - ‖u⁻¹‖ * ‖t‖)` if `‖u⁻¹‖ * ‖t‖ < 1`.
See Demmel, *Lecture 3 notes*, the bound on `norm(inv(A−E) − Z)`. -/
theorem norm_sub_inverse_le_of_norm_mul_lt_one {R : Type*} [NormedRing R]
    [HasSummableGeomSeries R] (u : Rˣ) {t : R} (ht : ‖(↑u⁻¹ : R)‖ * ‖t‖ < 1) :
    ‖Ring.inverse (↑u + t) - (↑u⁻¹ : R)‖ ≤
      ‖(↑u⁻¹ : R)‖ ^ 2 * ‖t‖ / (1 - ‖(↑u⁻¹ : R)‖ * ‖t‖) := by
  have hunit : IsUnit (↑u + t : R) := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact isUnit_of_subsingleton _
    have ht_inv : ‖t‖ < ‖(↑u⁻¹ : R)‖⁻¹ := by
      rwa [inv_eq_one_div, lt_div_iff₀ (Units.norm_pos u⁻¹), mul_comm]
    simpa only [Units.val_add] using (u.add t ht_inv).isUnit
  have hdiff : Ring.inverse (↑u + t) - (↑u⁻¹ : R) =
      Ring.inverse (↑u + t) * (-t) * (↑u⁻¹ : R) := by
    have hu : IsUnit (↑u + t : R) ↔ IsUnit (↑u : R) := iff_of_true hunit u.isUnit
    simpa only [Ring.inverse_unit, sub_add_eq_sub_sub, sub_self, zero_sub] using
      Ring.inverse_sub_inverse hu
  calc
    ‖Ring.inverse (↑u + t) - (↑u⁻¹ : R)‖ ≤
        ‖Ring.inverse (↑u + t)‖ * ‖t‖ * ‖(↑u⁻¹ : R)‖ := by
      rw [hdiff]
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact (norm_mul_le _ _).trans_eq (by rw [norm_neg])
    _ ≤ (‖(↑u⁻¹ : R)‖ / (1 - ‖(↑u⁻¹ : R)‖ * ‖t‖)) * ‖t‖ * ‖(↑u⁻¹ : R)‖ := by
      gcongr
      exact norm_inverse_add_le u ht
    _ = _ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      congr 1
      ring

end NormedRing
