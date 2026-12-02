/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Exceptional unit groups in the Gaussian and Eisenstein coordinate rings

The unit `omegaUnit` generates all units of `QuadraticAlgebra ℤ (-1) b` when `b = 0`
(Gaussian integers) or `b = 1` (Eisenstein integers), as shown by
`zpowers_omegaUnit_neg_one_zero_eq_top` and
`zpowers_omegaUnit_neg_one_one_eq_top`. Its orders `4` and `6`
are given by `isPrimitiveRoot_omegaUnit_neg_one_zero` and `isPrimitiveRoot_omegaUnit_neg_one_one`.
The unit counts use `ringOfIntegersEquiv`, `ringOfIntegersEquivHalf`, and
`card_units_of_isTotallyComplex`.
-/

public section

namespace QuadraticAlgebra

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

/-- The unit `ω` of the Gaussian integers is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_omegaUnit_neg_one_zero : IsPrimitiveRoot (omegaUnit (0 : ℤ)) 4 := by
  rw [IsPrimitiveRoot.iff_orderOf, ← orderOf_units, val_omegaUnit]
  let w : QuadraticAlgebra ℤ (-1) 0 := ω
  have hsq : w ^ 2 = -1 := omega_sq_eq_neg_one_neg_one_zero
  have h₂ : w ^ 2 ≠ 1 := by
    rw [hsq]
    intro h
    have hre := congrArg re h
    norm_num at hre
  have h₄ : w ^ 4 = 1 := by
    have hexp : 4 = 2 * 2 := by norm_num
    rw [hexp, pow_mul, hsq]
    norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₂prime : ¬ w ^ 2 ^ 1 = 1 := by simpa using h₂
  have h₄prime : w ^ 2 ^ (1 + 1) = 1 := by simpa using h₄
  simpa using orderOf_eq_prime_pow (p := 2) (n := 1) h₂prime h₄prime

/-- The unit `ω` generates the unit group of the Gaussian integers. -/
theorem zpowers_omegaUnit_neg_one_zero_eq_top : Subgroup.zpowers (omegaUnit (0 : ℤ)) = ⊤ := by
  have : Finite (QuadraticAlgebra ℤ (-1) 0)ˣ :=
    Nat.finite_of_card_ne_zero (natCard_units_neg_one_zero.trans_ne (by decide))
  exact Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, ← isPrimitiveRoot_omegaUnit_neg_one_zero.eq_orderOf,
      natCard_units_neg_one_zero])

/-- The unit group of the Gaussian integers is cyclic. -/
theorem isCyclic_units_neg_one_zero : IsCyclic (QuadraticAlgebra ℤ (-1) 0)ˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_omegaUnit_neg_one_zero_eq_top⟩

/-- The unit `ω` of the Eisenstein integers is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_omegaUnit_neg_one_one : IsPrimitiveRoot (omegaUnit (1 : ℤ)) 6 := by
  rw [IsPrimitiveRoot.iff_orderOf, ← orderOf_units, val_omegaUnit]
  let w : QuadraticAlgebra ℤ (-1) 1 := ω
  have hsq : w ^ 2 = w - 1 := omega_sq_eq_omega_sub_one_neg_one_one
  have hcube : w ^ 3 = -1 := by linear_combination (w + 1) * hsq
  have hsix : w ^ 6 = 1 := by
    have hexp : 6 = 3 * 2 := by norm_num
    rw [hexp, pow_mul, hcube]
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
  have hlo : 2 ≤ p := hp.two_le
  interval_cases p
  · simpa only [Nat.reduceDiv] using h₃
  · simpa only [Nat.reduceDiv] using h₂
  · exact ((by decide : ¬ Nat.Prime 4) hp).elim
  · exact ((by decide : ¬ 5 ∣ 6) hpd).elim
  · exact ((by decide : ¬ Nat.Prime 6) hp).elim

/-- The unit `ω` generates the unit group of the Eisenstein integers. -/
theorem zpowers_omegaUnit_neg_one_one_eq_top : Subgroup.zpowers (omegaUnit (1 : ℤ)) = ⊤ := by
  have : Finite (QuadraticAlgebra ℤ (-1) 1)ˣ :=
    Nat.finite_of_card_ne_zero (natCard_units_neg_one_one.trans_ne (by decide))
  exact Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, ← isPrimitiveRoot_omegaUnit_neg_one_one.eq_orderOf,
      natCard_units_neg_one_one])

/-- The unit group of the Eisenstein integers is cyclic. -/
theorem isCyclic_units_neg_one_one : IsCyclic (QuadraticAlgebra ℤ (-1) 1)ˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_omegaUnit_neg_one_one_eq_top⟩

end QuadraticAlgebra
