/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Native
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic

import TauCeti.Algebra.Field.Basic

/-!
# The native cup and the lowest Clebsch–Gordan vector

The fundamental Clebsch–Gordan vector has native tensor-basis coordinates
b₀₁ − q ([1]q / [1]q) • b₁₀. It equals the native cup exactly when q² ≠ 1,
including q² = -1, where the raw cup remains nonzero and its cap vanishes.
At q = ±1 the totalized quantum-integer ratio gives b₀₁ instead.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule Module

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The CG formula in the original native tensor basis, with its totalized ratio. -/
private theorem clebschGordanVector_one_eq_nativeChannelBasis :
    clebschGordanVector q 1 1 1 1 1 = nativeChannelBasis q (0, 1) +
      (-q * quantumInteger q 1 / quantumInteger q 1) • nativeChannelBasis q (1, 0) := by
  rw [clebschGordanVector_one, nativeChannelBasis_apply, nativeChannelBasis_apply,
    LadderModule.vec_one_one_zero,
    LadderModule.vec_one_one_one]
  norm_num

/-- All four native coordinates of the actual CG vector, without a generic hypothesis. -/
private theorem clebschGordanVector_one_coordinates :
    (nativeChannelBasis q).equivFun (clebschGordanVector q 1 1 1 1 1) (0, 0) = 0 ∧
    (nativeChannelBasis q).equivFun (clebschGordanVector q 1 1 1 1 1) (0, 1) = 1 ∧
    (nativeChannelBasis q).equivFun (clebschGordanVector q 1 1 1 1 1) (1, 0) =
      -q * quantumInteger q 1 / quantumInteger q 1 ∧
    (nativeChannelBasis q).equivFun (clebschGordanVector q 1 1 1 1 1) (1, 1) = 0 := by
  rw [clebschGordanVector_one_eq_nativeChannelBasis]
  simp only [map_add, map_smul, Basis.equivFun_self,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num

/-- The non-endpoint coefficient ratio identifies the CG vector with the raw cup. -/
private theorem nativeChannelCup_eq_clebschGordanVector_one_of_sq_ne_one
    (hq : q ^ 2 ≠ 1) :
    nativeChannelCup q = clebschGordanVector q 1 1 1 1 1 := by
  have hd : q - q⁻¹ ≠ 0 :=
    fun h => hq ((sub_inv_eq_zero_iff (Fact.out : q ≠ 0)).mp h)
  have hc := clebschGordanVector_one_coordinates q
  rw [quantumInteger_one hd] at hc
  simp only [mul_one, div_one] at hc
  apply (nativeChannelBasis q).equivFun.injective
  funext ⟨i, j⟩
  simp only [Basis.equivFun_apply]
  rw [nativeChannelCup_coordinates]
  simp only [Basis.equivFun_apply] at hc
  fin_cases i <;> fin_cases j
  · simpa using hc.1.symm
  · simpa using hc.2.1.symm
  · simpa using hc.2.2.1.symm
  · simpa using hc.2.2.2.symm

/-- At q²=1 the upstream totalized coefficient vanishes, leaving the pure tensor b₀₁. -/
theorem clebschGordanVector_one_of_sq_eq_one (hq : q ^ 2 = 1) :
    clebschGordanVector q 1 1 1 1 1 = nativeChannelBasis q (0, 1) := by
  have h1 : quantumInteger q 1 = 0 :=
    (quantumInteger_eq_zero_iff (Fact.out : q ≠ 0) 1).mpr (by simpa using hq)
  rw [clebschGordanVector_one_eq_nativeChannelBasis, h1]
  simp

/-- The comparison fails exactly at the totalized q=±1 endpoints. -/
theorem nativeChannelCup_eq_clebschGordanVector_one_iff :
    nativeChannelCup q = clebschGordanVector q 1 1 1 1 1 ↔ q ^ 2 ≠ 1 := by
  constructor
  · intro h hq
    have hc := congrFun (congrArg ((nativeChannelBasis q).equivFun) h) (1, 0)
    simp only [Basis.equivFun_apply] at hc
    rw [nativeChannelCup_coordinates, clebschGordanVector_one_of_sq_eq_one q hq] at hc
    simp only [Basis.repr_self] at hc
    have hz : q = 0 := by
      simpa using hc
    exact (Fact.out : q ≠ 0) hz
  · exact nativeChannelCup_eq_clebschGordanVector_one_of_sq_ne_one q

end TauCeti.UqSl2
