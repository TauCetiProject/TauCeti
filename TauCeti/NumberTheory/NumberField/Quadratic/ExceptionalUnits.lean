/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.Algebra.QuadraticAlgebra.Units

/-!
# Exceptional unit groups in the Gaussian and Eisenstein coordinate rings

The unit `omegaUnit` generates all units of `QuadraticAlgebra ℤ (-1) b` when `b = 0`
(Gaussian integers) or `b = 1` (Eisenstein integers), as shown by
`zpowers_omegaUnit_neg_one_zero_eq_top` and
`zpowers_omegaUnit_neg_one_one_eq_top`. Its orders `4` and `6`
are given by `TauCeti.QuadraticAlgebra.isPrimitiveRoot_omegaUnit_zero` and
`TauCeti.QuadraticAlgebra.isPrimitiveRoot_omegaUnit_one`.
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

/-- The unit `ω` generates the unit group of the Gaussian integers. -/
theorem zpowers_omegaUnit_neg_one_zero_eq_top : Subgroup.zpowers (omegaUnit (0 : ℤ)) = ⊤ := by
  have : Finite (QuadraticAlgebra ℤ (-1) 0)ˣ :=
    Nat.finite_of_card_ne_zero (natCard_units_neg_one_zero.trans_ne (by decide))
  exact Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers,
      ← (TauCeti.QuadraticAlgebra.isPrimitiveRoot_omegaUnit_zero (R := ℤ)).eq_orderOf,
      natCard_units_neg_one_zero])

/-- The unit group of the Gaussian integers is cyclic. -/
theorem isCyclic_units_neg_one_zero : IsCyclic (QuadraticAlgebra ℤ (-1) 0)ˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_omegaUnit_neg_one_zero_eq_top⟩

/-- The unit `ω` generates the unit group of the Eisenstein integers. -/
theorem zpowers_omegaUnit_neg_one_one_eq_top : Subgroup.zpowers (omegaUnit (1 : ℤ)) = ⊤ := by
  have : Finite (QuadraticAlgebra ℤ (-1) 1)ˣ :=
    Nat.finite_of_card_ne_zero (natCard_units_neg_one_one.trans_ne (by decide))
  exact Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers,
      ← (TauCeti.QuadraticAlgebra.isPrimitiveRoot_omegaUnit_one (R := ℤ)).eq_orderOf,
      natCard_units_neg_one_one])

/-- The unit group of the Eisenstein integers is cyclic. -/
theorem isCyclic_units_neg_one_one : IsCyclic (QuadraticAlgebra ℤ (-1) 1)ˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_omegaUnit_neg_one_one_eq_top⟩

end QuadraticAlgebra
