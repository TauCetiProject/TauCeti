/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.IntegralModel
import Mathlib.Tactic.LinearCombination

/-!
# Integral model of the signed cubic Nahm equation

For a root of `z³ - z + 1 = 0`, the coordinate inverse is integral and inverting 23
suffices to invert the Nahm discriminant. Thus over a number field the model for any
arithmetic denominator `Δ` divisible by 23 is precisely `ℤ[z, 1/Δ]`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, Example 4.1 and §4.2.
-/

public section

namespace TauCeti.SignedCubic

variable {R : Type*} [CommRing R] {z : R} (hz : z ^ 3 - z + 1 = 0)

/-- A root of the signed cubic is a unit with inverse `1 - z²`. -/
def unit : Rˣ :=
  Units.mkOfMulEqOne z (1 - z ^ 2) (by linear_combination -hz)

@[simp]
theorem coe_unit : (unit hz : R) = z :=
  (rfl)

@[simp]
theorem coe_inv_unit : (↑(unit hz)⁻¹ : R) = 1 - z ^ 2 :=
  (rfl)

/-- The cubic gives the formal sign for the one-by-one matrix with entry three. -/
theorem signedNahmEq :
    SignedNahmEq !![(3 : ℤ)] (nahmSign !![(3 : ℤ)]) (fun _ ↦ unit hz) := by
  rw [signedNahmEq_iff]
  intro i
  fin_cases i
  norm_num [nahmSign_apply, Fin.prod_univ_one, zpow_ofNat]
  linear_combination hz

/-- Polynomial expression for the Nahm discriminant, valid even in characteristic 23. -/
theorem discriminant :
    nahmDiscriminant !![(3 : ℤ)] (fun _ ↦ unit hz) = -z ^ 2 - z - 2 := by
  rw [nahmDiscriminant_of_unique]
  norm_num [zpow_neg, zpow_ofNat]
  linear_combination (2 * z ^ 4 - 3 * z ^ 3 - 4 * z ^ 2 + 4 * z + 5) * hz

/-- The numerator of the inverse discriminant clears the denominator 23. -/
theorem discriminant_mul :
    nahmDiscriminant !![(3 : ℤ)] (fun _ ↦ unit hz) * (2 * z ^ 2 + 3 * z - 9) = 23 := by
  rw [discriminant]
  linear_combination (-2 * z - 5) * hz

variable (h : IsUnit (23 : R))

/-- The nondegenerate signed solution obtained after inverting 23. -/
def solution : NondegenerateNahmSolution !![(3 : ℤ)]
    (nahmSign !![(3 : ℤ)]) R where
  coord _ := unit hz
  signedNahmEq := signedNahmEq hz
  isUnit_nahmDiscriminant := isUnit_of_dvd_unit ⟨_, (discriminant_mul hz).symm⟩ h

@[simp]
theorem solution_coord (i : Fin 1) : (solution hz h).coord i = unit hz :=
  (rfl)

include h in
/-- Explicit inverse discriminant in the coefficient ring. -/
theorem inverse_discriminant :
    Ring.inverse (nahmDiscriminant !![(3 : ℤ)] (fun _ ↦ unit hz)) =
      (2 * z ^ 2 + 3 * z - 9) * Ring.inverse (23 : R) := by
  rw [Ring.inverse_of_isUnit (isUnit_of_dvd_unit ⟨_, (discriminant_mul hz).symm⟩ h)]
  apply Units.inv_eq_of_mul_eq_one_right
  rw [IsUnit.unit_spec, ← mul_assoc, discriminant_mul, Ring.mul_inverse_cancel _ h]

/-- For every multiple of 23 that is invertible in the ambient ring, the model needs
only the root and the inverse arithmetic denominator as ring generators. -/
theorem integralModel_eq {Δ : ℕ} (hΔ : IsUnit (Δ : R)) (hd : 23 ∣ Δ) :
    nahmIntegralModel (solution hz (by
      simpa using isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hΔ)) hΔ =
      Subring.closure {z, Ring.inverse (Δ : R)} := by
  let B := Subring.closure {z, Ring.inverse (Δ : R)}
  have hzB : z ∈ B := Subring.subset_closure (by simp)
  have hi : Ring.inverse (Δ : R) ∈ B := Subring.subset_closure (by simp)
  have hB : IsUnit (Δ : B) :=
    IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (Ring.mul_inverse_cancel _ hΔ))
  have h23 : IsUnit (23 : B) := by
    simpa using isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hB
  have hi23 : Ring.inverse (23 : R) ∈ B := by
    have e := h23.map_ringInverse B.subtype
    rw [map_ofNat] at e
    rw [← e]
    exact Subtype.property _
  have hR : IsUnit (23 : R) := by simpa using isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hΔ
  apply le_antisymm
  · rw [nahmIntegralModel_le_iff, funext (solution_coord hz _), inverse_discriminant hz hR]
    refine ⟨hi, mul_mem ?_ hi23, fun _ ↦ hzB, fun _ ↦ ?_⟩
    · exact sub_mem (add_mem (mul_mem (ofNat_mem B _) (pow_mem hzB 2))
        (mul_mem (ofNat_mem B _) hzB)) (ofNat_mem B _)
    · rw [coe_inv_unit]
      exact sub_mem (one_mem B) (pow_mem hzB 2)
  · rw [Subring.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hc := nahmIntegralModel.coord_mem (solution hz hR) hΔ 0
    rw [solution_coord, coe_unit] at hc
    exact ⟨hc, nahmIntegralModel.inverse_mem _ _⟩

end TauCeti.SignedCubic
