/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Basic
import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Norm
/-! # The Gaussian extension of ℚ₂

Its conductor exponent is two. The unit three obstructs a smaller exponent. -/
namespace TauCeti.ClassFieldTheory
/-- The Gaussian extension at two has conductor exponent two. -/
public theorem conductorExponent_dyadicSqrtNegOne :
    conductorExponent ℚ_[2] DyadicSqrtNegOne = 2 := by
  apply conductorExponent_eq_succ_of_unitFiltration _ _ (n := 1)
  · rw [normGroup_def, range_normUnits_quadraticAlgebra]
    exact unitFiltration_two_le_quadraticNormSubgroup_neg_one_padicTwo
  · rw [normGroup_def, range_normUnits_quadraticAlgebra]
    obtain ⟨hu, hn⟩ := three_mem_unitFiltration_one_notMem_quadraticNormSubgroup_neg_one_padicTwo
    exact fun h ↦ hn (h hu)
end TauCeti.ClassFieldTheory
