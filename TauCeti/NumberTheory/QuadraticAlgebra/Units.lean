/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Units in the Gaussian and Eisenstein coordinate rings

The integral generator `ω` is a unit in `QuadraticAlgebra R (-1) b`. Over `ℤ`, it generates
all units when `b = 0` (Gaussian integers) or `b = 1` (Eisenstein integers), as shown by
`zpowers_omegaUnit_neg_one_zero` and `zpowers_omegaUnit_neg_one_one`. The unit counts use
`ringOfIntegersEquiv`, `ringOfIntegersEquivHalf`, and `card_units_of_isTotallyComplex`.
-/

public section

namespace QuadraticAlgebra

/-- The generator `ω` as a unit of `QuadraticAlgebra R (-1) b`, with inverse `b - ω`. -/
def omegaUnit {R : Type*} [CommRing R] (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  Units.mkOfMulEqOne ω ⟨b, -1⟩ (by
    rw [omega_mul_mk]
    ext <;> simp)

/-- The underlying coordinate of `omegaUnit b` is `ω`. -/
@[simp] theorem omegaUnit_coe {R : Type*} [CommRing R] (b : R) :
    ↑(omegaUnit b) = (ω : QuadraticAlgebra R (-1) b) := by
  rw [omegaUnit, Units.val_mkOfMulEqOne]

/-- The inverse of `omegaUnit b` has coordinates `⟨b, -1⟩`. -/
@[simp] theorem omegaUnit_inv_coe {R : Type*} [CommRing R] (b : R) :
    ↑((omegaUnit b)⁻¹) = (⟨b, -1⟩ : QuadraticAlgebra R (-1) b) := by
  rw [omegaUnit, Units.mkOfMulEqOne, Units.inv_mk]

/-- In the Eisenstein coordinate model, the generator satisfies `ω² = ω - 1`. -/
@[simp] theorem omega_sq_eq_omega_sub_one_neg_one_one {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 1) ^ 2 = ω - 1 := by
  rw [sq, omega_mul_omega_eq_mk]
  ext <;> simp

/-- The Gaussian integers have exactly `4` units. -/
theorem natCard_units_neg_one_zero : Nat.card (QuadraticAlgebra ℤ (-1) 0)ˣ = 4 := by
  have : Fact (¬ IsSquare (-1 : ℤ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
  have : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) :=
    isTotallyComplex_iff.mpr (by norm_num)
  have hsf : Squarefree (-1 : ℤ) := isUnit_neg_one.squarefree
  let e := ringOfIntegersEquiv hsf (by decide)
  rw [← Nat.card_congr (Units.mapEquiv e.toRingEquiv.toMulEquiv).toEquiv]
  norm_num [TauCeti.NumberField.Units.card_units_of_isTotallyComplex
    (finrank_eq_two _ _) minpoly_integralSqrt_omega hsf]

/-- The Eisenstein integers have exactly `6` units. -/
theorem natCard_units_neg_one_one : Nat.card (QuadraticAlgebra ℤ (-1) 1)ˣ = 6 := by
  have : Fact (¬ IsSquare (-3 : ℤ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
  have : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0) :=
    isTotallyComplex_iff.mpr (by norm_num)
  have hsf : Squarefree (-3 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_three)).squarefree
  let e : NumberField.RingOfIntegers (QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0) ≃ₐ[ℤ]
      QuadraticAlgebra ℤ (-1) 1 := ringOfIntegersEquivHalf hsf (by decide)
  rw [← Nat.card_congr (Units.mapEquiv e.toRingEquiv.toMulEquiv).toEquiv]
  norm_num [TauCeti.NumberField.Units.card_units_of_isTotallyComplex
    (finrank_eq_two _ _) minpoly_integralSqrt_omega hsf]

/-- The unit `ω` generates the unit group of the Gaussian integers. -/
theorem orderOf_omegaUnit_neg_one_zero : orderOf (omegaUnit (0 : ℤ)) = 4 := by
  rw [← orderOf_units]
  simp only [omegaUnit_coe]
  let w : QuadraticAlgebra ℤ (-1) 0 := ω
  have hsq : w ^ 2 = -1 := by
    rw [sq, omega_mul_omega_eq_mk]
    ext <;> simp
  have hfour : w ^ 4 = 1 := by
    have hfactor : (4 : ℕ) = 2 * 2 := by decide
    rw [hfactor, pow_mul, hsq]
    norm_num
  have h₂ : w ^ 2 ≠ 1 := by
    rw [hsq]
    intro h
    have hre := congrArg re h
    norm_num at hre
  apply orderOf_eq_of_pow_and_pow_div_prime hfour
  intro p hp hpd
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hpd
  interval_cases p <;> first
    | exact h₂
    | exact ((by decide : ¬ Nat.Prime _) hp).elim
    | exact ((by decide : ¬ _ ∣ _) hpd).elim

theorem zpowers_omegaUnit_neg_one_zero : Subgroup.zpowers (omegaUnit (0 : ℤ)) = ⊤ := by
  have : Finite (QuadraticAlgebra ℤ (-1) 0)ˣ :=
    Nat.finite_of_card_ne_zero (natCard_units_neg_one_zero.trans_ne (by decide))
  exact Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, orderOf_omegaUnit_neg_one_zero, natCard_units_neg_one_zero])

/-- The unit group of the Gaussian integers is cyclic, with generator `ω`. -/
theorem isCyclic_units_neg_one_zero : IsCyclic (QuadraticAlgebra ℤ (-1) 0)ˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_omegaUnit_neg_one_zero⟩

/-- The unit `ω` of the Eisenstein integers is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_units_neg_one_one_omega : IsPrimitiveRoot (omegaUnit (1 : ℤ)) 6 := by
  rw [IsPrimitiveRoot.iff_orderOf, ← orderOf_units]
  simp only [omegaUnit_coe]
  let w : QuadraticAlgebra ℤ (-1) 1 := ω
  have hsq : w ^ 2 = w - 1 := omega_sq_eq_omega_sub_one_neg_one_one
  have hcube : w ^ 3 = -1 := by
    calc
      w ^ 3 = (w - 1) * w := by rw [pow_succ, hsq]
      _ = w ^ 2 - w := by ring
      _ = -1 := by rw [hsq]; ring
  have hsix : w ^ 6 = 1 := by
    have hfactor : (6 : ℕ) = 3 * 2 := by decide
    rw [hfactor, pow_mul, hcube]
    norm_num
  have h₂ : w ^ 2 ≠ 1 := by
    intro h
    have him := congrArg im (hsq.symm.trans h)
    norm_num [w] at him
  have h₃ : w ^ 3 ≠ 1 := by
    rw [hcube]
    intro h
    have hre := congrArg re h
    norm_num at hre
  apply orderOf_eq_of_pow_and_pow_div_prime hsix
  intro p hp hpd
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hpd
  interval_cases p <;> first
    | exact h₂
    | exact h₃
    | exact ((by decide : ¬ Nat.Prime _) hp).elim
    | exact ((by decide : ¬ _ ∣ _) hpd).elim

/-- The unit `ω` generates the unit group of the Eisenstein integers. -/
theorem zpowers_omegaUnit_neg_one_one : Subgroup.zpowers (omegaUnit (1 : ℤ)) = ⊤ := by
  have : Finite (QuadraticAlgebra ℤ (-1) 1)ˣ :=
    Nat.finite_of_card_ne_zero (natCard_units_neg_one_one.trans_ne (by decide))
  exact Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, ← isPrimitiveRoot_units_neg_one_one_omega.eq_orderOf,
      natCard_units_neg_one_one])

/-- The unit group of the Eisenstein integers is cyclic, with generator `ω`. -/
theorem isCyclic_units_neg_one_one : IsCyclic (QuadraticAlgebra ℤ (-1) 1)ˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_omegaUnit_neg_one_one⟩

end QuadraticAlgebra
