/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.Algebra.QuadraticAlgebra.Units

/-!
# Exceptional unit groups in the Gaussian and Eisenstein coordinate rings

The unit `omegaUnit` generates all units of `QuadraticAlgebra ℤ (-1) b` when `b = 0`
(Gaussian integers) or `b = 1` (Eisenstein integers), as shown by
`zpowers_omegaUnit_neg_one_zero_eq_top` and
`zpowers_omegaUnit_neg_one_one_eq_top`. Its orders `4` and `6`
are given by `TauCeti.QuadraticAlgebra.isPrimitiveRoot_omegaUnit_zero` and
`TauCeti.QuadraticAlgebra.isPrimitiveRoot_omegaUnit_one`.
The unit counts are `QuadraticAlgebra.card_units_neg_one_zero` and
`QuadraticAlgebra.card_units_neg_one_one`.
-/

public section

namespace QuadraticAlgebra

/-- The unit `ω` generates the unit group of the Gaussian integers. -/
theorem zpowers_omegaUnit_neg_one_zero_eq_top : Subgroup.zpowers (omegaUnit (0 : ℤ)) = ⊤ := by
  have : Finite (QuadraticAlgebra ℤ (-1) 0)ˣ :=
    Nat.finite_of_card_ne_zero (card_units_neg_one_zero.trans_ne (by decide))
  exact Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers,
      ← (TauCeti.QuadraticAlgebra.isPrimitiveRoot_omegaUnit_zero (R := ℤ)).eq_orderOf,
      card_units_neg_one_zero])

/-- The unit group of the Gaussian integers is cyclic. -/
theorem isCyclic_units_neg_one_zero : IsCyclic (QuadraticAlgebra ℤ (-1) 0)ˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_omegaUnit_neg_one_zero_eq_top⟩

/-- The unit `ω` generates the unit group of the Eisenstein integers. -/
theorem zpowers_omegaUnit_neg_one_one_eq_top : Subgroup.zpowers (omegaUnit (1 : ℤ)) = ⊤ := by
  have : Finite (QuadraticAlgebra ℤ (-1) 1)ˣ :=
    Nat.finite_of_card_ne_zero (card_units_neg_one_one.trans_ne (by decide))
  exact Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers,
      ← (TauCeti.QuadraticAlgebra.isPrimitiveRoot_omegaUnit_one (R := ℤ)).eq_orderOf,
      card_units_neg_one_one])

/-- The unit group of the Eisenstein integers is cyclic. -/
theorem isCyclic_units_neg_one_one : IsCyclic (QuadraticAlgebra ℤ (-1) 1)ˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_omegaUnit_neg_one_one_eq_top⟩

end QuadraticAlgebra
