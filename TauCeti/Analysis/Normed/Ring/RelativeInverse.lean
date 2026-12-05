/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Relative inverse displacement

A left inverse of `1 + E` differs from `1` in norm by at most
`‖E‖ / (1 - ‖E‖)` when `‖E‖ < 1`. Factoring the perturbed operator yields the
corresponding bound for the relative inverse. Summability of geometric series is used
only to establish the existence of the perturbed unit.

The perturbation factorization is adapted from [Axiom Math's `AreaLaw2D`](https://github.com/AxiomMath/AreaLaw2D/blob/7768136b2e90d736e5de25a6d857b2ea4fdea7b2/AreaLawForMathlib/Analysis/Normed/Ring/NeumannInverse.lean#L45-L86), credited there to the TNLean contributors and LionSR/QICLean.
-/

public section

namespace NormedRing

/-- A left inverse of `1 + E` differs from `1` by at most `‖E‖ / (1 - ‖E‖)`. -/
theorem norm_sub_one_le_div_of_mul_one_add_eq_one {R : Type*} [SeminormedRing R]
    {X E : R} (h : X * (1 + E) = 1) (hE : ‖E‖ < 1) :
    ‖X - 1‖ ≤ ‖E‖ / (1 - ‖E‖) := by
  rw [mul_add, mul_one] at h
  have hdiff : X - 1 = -E - (X - 1) * E := by
    calc
      X - 1 = -(X * E) := by rw [← h]; abel
      _ = -E - (X - 1) * E := by noncomm_ring
  have hle : ‖X - 1‖ ≤ ‖E‖ + ‖X - 1‖ * ‖E‖ := calc
    ‖X - 1‖ = ‖-E - (X - 1) * E‖ := congrArg (fun r : R ↦ ‖r‖) hdiff
    _ ≤ ‖-E‖ + ‖(X - 1) * E‖ := norm_sub_le _ _
    _ ≤ ‖E‖ + ‖X - 1‖ * ‖E‖ := add_le_add (le_of_eq (norm_neg E)) (_root_.norm_mul_le (X - 1) E)
  rw [le_div_iff₀ (sub_pos.mpr hE)]
  linarith only [hle]

/-- If the perturbation of a unit is already known to be a unit, the relative inverse
displacement is controlled by the norm of the relative perturbation. -/
theorem norm_inverse_add_mul_sub_one_le {R : Type*} [SeminormedRing R] (u : Rˣ) {D : R}
    (huD : IsUnit ((u : R) + D)) (h : ‖(↑u⁻¹ : R) * D‖ < 1) :
    ‖Ring.inverse ((u : R) + D) * (u : R) - 1‖ ≤
      ‖(↑u⁻¹ : R) * D‖ / (1 - ‖(↑u⁻¹ : R) * D‖) := by
  apply norm_sub_one_le_div_of_mul_one_add_eq_one _ h
  have hfactor : (u : R) * (1 + (↑u⁻¹ : R) * D) = (u : R) + D := by
    simp [mul_add, ← mul_assoc]
  rw [mul_assoc, hfactor]
  exact Ring.inverse_mul_cancel _ huD

/-- In a normed ring with summable geometric series, a unit remains a unit under an
additive perturbation whose relative norm is less than one. -/
theorem isUnit_add_of_norm_inv_mul_lt_one {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (u : Rˣ) {D : R} (h : ‖(↑u⁻¹ : R) * D‖ < 1) : IsUnit ((u : R) + D) := by
  have hnorm : ‖-((↑u⁻¹ : R) * D)‖ < 1 := by rwa [norm_neg]
  have hnear : IsUnit (1 + (↑u⁻¹ : R) * D) := by
    simpa only [sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one hnorm
  simpa [mul_add, ← mul_assoc] using u.isUnit.mul hnear

end NormedRing
