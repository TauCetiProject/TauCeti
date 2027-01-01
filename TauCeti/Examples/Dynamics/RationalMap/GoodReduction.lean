/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Dynamics.RationalMap.BaseChange
public import TauCeti.Dynamics.RationalMap.GoodReduction
public import TauCeti.Examples.Dynamics.RationalMap.HomogeneousLift

import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Polynomial.Resultant.LinearSubst

/-!
# Checks for good reduction of rational maps

* `(z² + 2) / z` has good reduction at every prime except `2`; its normalized lift
  `(X₀² + 2 X₁², X₀ X₁)` has resultant `2`
  (`TauCeti.Examples.RationalMap.hasGoodReduction_sqAddTwoDiv_iff`). Scaling the lift by `2` gives
  the resultant `32`, which is why lifts have to be normalized
  (`TauCeti.Examples.RationalMap.binaryResultant_two_smul_sqAddTwoDiv`).
* At the prime `2`, `(z² + 2) / z` sends `0` to `∞`, but both of its reduced forms vanish at
  `[0 : 1]` (`TauCeti.Examples.RationalMap.sqAddTwoDiv_at_two`).
* `z² + c` with `c ∈ ℤ` has good reduction at every prime, as do its iterates, whose reductions are
  the iterates of the map `z² + c` over the residue field
  (`TauCeti.Examples.RationalMap.hasGoodReduction_X_sq_add_intCast`,
  `TauCeti.Examples.RationalMap.reduction_X_sq_add_intCast_pow`).
* `z² / 2` has bad reduction at `2`, although it is conjugate over `ℚ₂` to `z²`, which has good
  reduction (`TauCeti.Examples.RationalMap.not_hasGoodReduction_half_X_sq`,
  `TauCeti.Examples.RationalMap.conj_half_X_sq`).
* The constant map `2` has good reduction at `2`, although its leading coefficient is not a unit
  (`TauCeti.Examples.RationalMap.hasGoodReduction_const_two`).
* `z² + 1 / 2` has bad reduction at `2`, although its leading coefficient is a unit: its
  coefficients are not integral. Its normalized forms `(2 X₀² + X₁², 2 X₁²)` have resultant `16`
  (`TauCeti.Examples.RationalMap.not_hasGoodReduction_X_sq_add_half`,
  `TauCeti.Examples.RationalMap.exists_isNormalizedModel_X_sq_add_half`).
-/

open MvPolynomial TauCeti.RationalMap
open scoped LinearAlgebra.Projectivization Polynomial

public section

namespace TauCeti.Examples.RationalMap

open TauCeti.Examples.HomogeneousLift

variable (p : ℕ) [Fact p.Prime]

/-- The residue of `2` in the residue field of `ℤ_[2]` is `0`. -/
private theorem residue_two : IsLocalRing.residue ℤ_[2] 2 = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

/-! ### The map `(z² + 2) / z` -/

/-- The forms `(X₀² + 2 X₁², X₀ X₁)` over `ℤ_[p]` are a normalized model of the lift of
`z ↦ (z² + 2) / z` over `ℚ_[p]`. -/
theorem isNormalizedModel_sqAddTwoDiv :
    (sqAddTwoDiv.map (algebraMap ℚ ℚ_[p])).IsNormalizedModel
      (![X 0 ^ 2 + C 2 * X 1 ^ 2, X 0 * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ_[p]) where
  map_eq_forms i := by
    fin_cases i <;> simp [map_ofNat]
  exists_isUnit_coeff := ⟨1, Finsupp.single 0 1 + Finsupp.single 1 1, by
    simp [X, coeff_monomial]⟩

/-- `z ↦ (z² + 2) / z` has good reduction at every prime except `2`. -/
theorem hasGoodReduction_sqAddTwoDiv_iff :
    HasGoodReduction ℤ_[p] (map (algebraMap ℚ ℚ_[p]) (mk sqAddTwoDiv)) ↔ p ≠ 2 := by
  have h := isNormalizedModel_sqAddTwoDiv p
  have hres := h.algebraMap_binaryResultant
  rw [HomogeneousLift.forms_map, HomogeneousLift.forms_map, binaryResultant_map] at hres
  simp only [forms_sqAddTwoDiv,
    Matrix.cons_val_zero, Matrix.cons_val_one, binaryResultant_X_sq_add_two_X_mul_X] at hres
  replace hres := hres.trans <| (map_ofNat (algebraMap ℚ ℚ_[p]) 2).trans
    (map_ofNat (algebraMap ℤ_[p] ℚ_[p]) 2).symm
  rw [map_mk, h.hasGoodReduction_mk_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, IsFractionRing.injective ℤ_[p] ℚ_[p] hres]
  rw [show (OfNat.ofNat 2 : ℤ_[p]) = (2 : ℕ) from Nat.cast_ofNat.symm, PadicInt.isUnit_natCast_iff,
    Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two]

/-- The lift `(2 X₀² + 4 X₁², 2 X₀ X₁)` of `z ↦ (z² + 2) / z`, which is not normalized at `2`, has
resultant `32`. -/
theorem binaryResultant_two_smul_sqAddTwoDiv :
    ((2 : ℚ) • sqAddTwoDiv.forms 0).binaryResultant ((2 : ℚ) • sqAddTwoDiv.forms 1) 2 2 = 32 := by
  rw [binaryResultant_smul_smul]
  simp only [forms_sqAddTwoDiv, Matrix.cons_val_zero, Matrix.cons_val_one,
    binaryResultant_X_sq_add_two_X_mul_X]
  norm_num

/-- At the prime `2` of bad reduction, `z ↦ (z² + 2) / z` sends `0 = [0 : 1]` to `∞ = [1 : 0]`, but
the reductions of its normalized forms `(X₀² + 2 X₁², X₀ X₁)` both vanish at `[0 : 1]`, so they give
no value there. -/
theorem sqAddTwoDiv_at_two :
    toEnd (map (algebraMap ℚ ℚ_[2]) (mk sqAddTwoDiv)) (Projectivization.mk _ ![0, 1] (by simp)) =
        Projectivization.mk _ ![1, 0] (by simp) ∧
      ∀ i, eval ![0, 1] (MvPolynomial.map (IsLocalRing.residue ℤ_[2])
        ((![X 0 ^ 2 + C 2 * X 1 ^ 2, X 0 * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ_[2]) i)) = 0 := by
  constructor
  · rw [map_mk, toEnd_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨2, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [map_ofNat]
  · intro i
    fin_cases i <;> simp [residue_two]

/-! ### Polynomial maps -/

/-- `z ↦ z² + c` with `c ∈ ℤ` has good reduction at every prime. -/
theorem hasGoodReduction_X_sq_add_intCast (c : ℤ) :
    HasGoodReduction ℤ_[p]
      (ofPolynomial ((Polynomial.X ^ 2 + Polynomial.C (c : ℤ_[p])).map (algebraMap _ ℚ_[p]))) := by
  rw [hasGoodReduction_ofPolynomial_map_iff, Polynomial.leadingCoeff_X_pow_add_C two_pos]
  exact .inl isUnit_one

/-- The reductions of the iterates of `z ↦ z² + c`, for `c ∈ ℤ`, are the iterates of
`z ↦ z² + c` over the residue field. -/
theorem reduction_X_sq_add_intCast_pow (c : ℤ) (n : ℕ) :
    ((hasGoodReduction_X_sq_add_intCast p c).pow n).reduction =
      ofPolynomial (Polynomial.X ^ 2 + Polynomial.C (c : IsLocalRing.ResidueField ℤ_[p])) ^ n := by
  rw [(hasGoodReduction_X_sq_add_intCast p c).reduction_pow,
    HasGoodReduction.reduction_ofPolynomial_map]
  simp

/-- The constant map with value `2` has good reduction at `2`. -/
theorem hasGoodReduction_const_two :
    HasGoodReduction ℤ_[2]
      (ofPolynomial ((Polynomial.C (2 : ℤ_[2])).map (algebraMap _ ℚ_[2]))) := by
  rw [hasGoodReduction_ofPolynomial_map_iff]
  simp

/-- `Res_{2,2}(a X₀² + b X₁², 2 X₁²) = (2 a)²`. -/
theorem binaryResultant_half {R : Type*} [CommRing R] (a b : R) :
    (C a * X 0 ^ 2 + C b * X 1 ^ 2 : MvPolynomial (Fin 2) R).binaryResultant (C 2 * X 1 ^ 2) 2 2 =
      (2 * a) ^ 2 := by
  have h := binaryResultant_smul_add_smul a b 0 2 (X 0 ^ 2) (X 1 ^ 2) 2
  simp only [smul_eq_C_mul, map_zero, zero_mul, zero_add] at h
  rw [h, binaryResultant_X_pow_X_pow]
  ring

/-- The lift `(a X₀² + b X₁², 2 X₁²)` over `ℚ₂` of `z ↦ (a z² + b) / 2`, for `a ≠ 0`; its resultant
is `(2 a)²`. -/
private noncomputable def halfLift (a b : ℤ_[2]) (ha : a ≠ 0) :
    TauCeti.HomogeneousLift ℚ_[2] 2 where
  forms := ![C (algebraMap ℤ_[2] ℚ_[2] a) * X 0 ^ 2 + C (algebraMap ℤ_[2] ℚ_[2] b) * X 1 ^ 2,
    C 2 * X 1 ^ 2]
  isHomogeneous_forms := Fin.forall_fin_two.mpr
    ⟨((isHomogeneous_X_pow 0 2).C_mul _).add ((isHomogeneous_X_pow 1 2).C_mul _),
      (isHomogeneous_X_pow 1 2).C_mul _⟩
  forms_ne_zero h := by simpa using congrFun h 1
  binaryResultant_forms_ne_zero := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, binaryResultant_half]
    simpa using ha

private theorem mk_halfLift (a b : ℤ_[2]) (ha : a ≠ 0) :
    mk (halfLift a b ha) =
      ofPolynomial (Polynomial.C (algebraMap ℤ_[2] ℚ_[2] a / 2) * Polynomial.X ^ 2 +
        Polynomial.C (algebraMap ℤ_[2] ℚ_[2] b / 2)) := by
  rw [← mk_ofPolynomial]
  refine mk_eq_mk_of_aeval_X_one_mul_eq two_ne_zero ?_
  have h₁ (q : ℚ_[2][X]) :
      (aeval ![Polynomial.X, 1] ((HomogeneousLift.ofPolynomial q).forms 1) : ℚ_[2][X]) = 1 := by
    simp [Polynomial.toTupleMvPolynomial_one_eq]
  rw [h₁, HomogeneousLift.forms_ofPolynomial, Polynomial.toTupleMvPolynomial_zero_eq,
    Polynomial.aeval_homogenize_X_one _ le_rfl]
  simp only [halfLift, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
    aeval_X, algHom_C, Polynomial.algebraMap_eq, one_pow, mul_one, add_mul,
    ← Polynomial.C_mul, div_mul_cancel₀ _ (two_ne_zero (α := ℚ_[2]))]
  rw [mul_right_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ two_ne_zero]

private theorem isNormalizedModel_halfLift {a b : ℤ_[2]} (ha : a ≠ 0) (hab : IsUnit a ∨ IsUnit b) :
    (halfLift a b ha).IsNormalizedModel
      (![C a * X 0 ^ 2 + C b * X 1 ^ 2, C 2 * X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℤ_[2]) where
  map_eq_forms i := by fin_cases i <;> simp [halfLift, map_ofNat]
  exists_isUnit_coeff := by
    refine hab.elim (fun h ↦ ⟨0, Finsupp.single 0 2, ?_⟩) fun h ↦ ⟨0, Finsupp.single 1 2, ?_⟩ <;>
      simpa [coeff_X_pow, Finsupp.single_eq_single_iff] using h

/-- The map `z ↦ (a z² + b) / 2`, where `a` and `b` are in `ℤ_[2]`, `a ≠ 0` and one of them is a
unit, has bad reduction at `2`: the second of its normalized forms `(a X₀² + b X₁², 2 X₁²)` reduces
to `0`. -/
theorem not_hasGoodReduction_half {a b : ℤ_[2]} (ha : a ≠ 0) (hab : IsUnit a ∨ IsUnit b) :
    ¬ HasGoodReduction ℤ_[2] (ofPolynomial
      (Polynomial.C (algebraMap ℤ_[2] ℚ_[2] a / 2) * Polynomial.X ^ 2 +
        Polynomial.C (algebraMap ℤ_[2] ℚ_[2] b / 2))) := by
  rw [← mk_halfLift a b ha, (isNormalizedModel_halfLift ha hab).hasGoodReduction_mk_iff_map_residue]
  simp [residue_two]

/-- `z ↦ z² / 2` has bad reduction at `2`. -/
theorem not_hasGoodReduction_half_X_sq :
    ¬ HasGoodReduction ℤ_[2] (ofPolynomial (Polynomial.C (1 / 2 : ℚ_[2]) * Polynomial.X ^ 2)) := by
  simpa using not_hasGoodReduction_half one_ne_zero (b := 0) (.inl isUnit_one)

/-- Conjugating `z ↦ z² / 2` by `z ↦ 2 z` gives `z ↦ z²`, which has good reduction at `2`. -/
theorem conj_half_X_sq :
    ofPolynomial (Polynomial.C (1 / 2 : ℚ_[2]) * Polynomial.X) *
        ofPolynomial (Polynomial.C (1 / 2 : ℚ_[2]) * Polynomial.X ^ 2) *
        ofPolynomial (Polynomial.C 2 * Polynomial.X) = ofPolynomial (Polynomial.X ^ 2) ∧
      ofPolynomial (Polynomial.C (1 / 2 : ℚ_[2]) * Polynomial.X) *
        ofPolynomial (Polynomial.C 2 * Polynomial.X) = 1 ∧
      ofPolynomial (Polynomial.C 2 * Polynomial.X) *
        ofPolynomial (Polynomial.C (1 / 2 : ℚ_[2]) * Polynomial.X) = 1 ∧
      HasGoodReduction ℤ_[2] (ofPolynomial (Polynomial.X ^ 2 : ℚ_[2][X])) := by
  refine ⟨?_, ?_, ?_, by simpa using hasGoodReduction_X_sq_add_intCast 2 0⟩
  · rw [← ofPolynomial_comp, ← ofPolynomial_comp]
    congr 1
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp,
      mul_pow, ← mul_assoc, ← map_mul, ← map_pow]
    norm_num
  all_goals
    rw [← ofPolynomial_comp, ← ofPolynomial_X]
    congr 1
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul]
    norm_num

/-- `(2 X₀² + X₁², 2 X₁²)` is a normalized model at `2` of a lift of `z ↦ z² + 1 / 2`. Its resultant
is `16`, and both reduced forms vanish at `∞ = [1 : 0]`. -/
theorem exists_isNormalizedModel_X_sq_add_half :
    ∃ F : TauCeti.HomogeneousLift ℚ_[2] 2,
      mk F = ofPolynomial (Polynomial.X ^ 2 + Polynomial.C (1 / 2 : ℚ_[2])) ∧
      F.IsNormalizedModel
        (![C 2 * X 0 ^ 2 + C 1 * X 1 ^ 2, C 2 * X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℤ_[2]) ∧
      (C 2 * X 0 ^ 2 + C 1 * X 1 ^ 2 : MvPolynomial (Fin 2) ℤ_[2]).binaryResultant
        (C 2 * X 1 ^ 2) 2 2 = 16 ∧
      ∀ i, eval ![1, 0] (MvPolynomial.map (IsLocalRing.residue ℤ_[2])
        ((![C 2 * X 0 ^ 2 + C 1 * X 1 ^ 2, C 2 * X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℤ_[2])
          i)) = 0 := by
  refine ⟨halfLift 2 1 two_ne_zero, ?_, isNormalizedModel_halfLift _ (.inr isUnit_one), ?_, ?_⟩
  · rw [mk_halfLift, map_ofNat, map_one, div_self two_ne_zero, Polynomial.C_1, one_mul]
  · rw [binaryResultant_half]
    norm_num
  · intro i
    fin_cases i <;> simp [residue_two]

/-- `z ↦ z² + 1 / 2` has bad reduction at `2`. -/
theorem not_hasGoodReduction_X_sq_add_half :
    ¬ HasGoodReduction ℤ_[2]
      (ofPolynomial (Polynomial.X ^ 2 + Polynomial.C (1 / 2 : ℚ_[2]))) := by
  have h := not_hasGoodReduction_half (a := 2) two_ne_zero (.inr isUnit_one)
  rwa [map_ofNat, map_one, div_self two_ne_zero, Polynomial.C_1, one_mul] at h

end TauCeti.Examples.RationalMap
