/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Native
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic

/-!
# The native cup and the lowest Clebsch–Gordan vector

This module compares the actual m=n=1, j=1 Clebsch–Gordan vector with the native
fundamental cup in its tensor basis. Their equality holds exactly when q² ≠ 1.
The comparison includes q² = -1, where the raw cup remains nonzero and its cap
vanishes. At q = ±1 the totalized quantum-integer ratio gives b₀₁ instead.

nativeChannelCG_one_basis and nativeChannelCG_one_coordinates retain that ratio;
nativeChannelCup_eq_clebschGordanVector_one_iff supplies the sharp comparison.
The cap, counit action and cup-cap operator can therefore use the existing
native channel API without assuming a full generic Clebsch–Gordan decomposition.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule Module

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The public CG formula in the original native tensor basis, with its totalized ratio. -/
theorem nativeChannelCG_one_basis :
    clebschGordanVector q 1 1 1 1 1 = nativeChannelBasis q (0, 1) +
      (-q * quantumInteger q 1 / quantumInteger q 1) • nativeChannelBasis q (1, 0) := by
  have h0 : LadderModule.vec q 1 1 0 = LadderModule.basis q 1 1 (0 : Fin 2) :=
    LadderModule.vec_coe (0 : Fin 2)
  have h1 : LadderModule.vec q 1 1 1 = LadderModule.basis q 1 1 (1 : Fin 2) :=
    LadderModule.vec_coe (1 : Fin 2)
  rw [clebschGordanVector_one, nativeChannelBasis_apply, nativeChannelBasis_apply, h0, h1]
  norm_num

/-- All four native coordinates of the actual CG vector, without a generic hypothesis. -/
theorem nativeChannelCG_one_coordinates :
    nativeChannelCoordinates q (clebschGordanVector q 1 1 1 1 1) (0, 0) = 0 ∧
    nativeChannelCoordinates q (clebschGordanVector q 1 1 1 1 1) (0, 1) = 1 ∧
    nativeChannelCoordinates q (clebschGordanVector q 1 1 1 1 1) (1, 0) =
      -q * quantumInteger q 1 / quantumInteger q 1 ∧
    nativeChannelCoordinates q (clebschGordanVector q 1 1 1 1 1) (1, 1) = 0 := by
  rw [nativeChannelCG_one_basis]
  simp only [nativeChannelCoordinates, map_add, map_smul, Basis.equivFun_self,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num

/-- The non-endpoint coefficient ratio identifies the CG vector with the raw cup. -/
private theorem nativeChannelCup_eq_clebschGordanVector_one_of_sq_ne_one
    (hq : q ^ 2 ≠ 1) :
    nativeChannelCup q = clebschGordanVector q 1 1 1 1 1 := by
  have hd : q - q⁻¹ ≠ 0 := by
    intro h
    have hh := congrArg (fun z : ℂ => z * q) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ (Fact.out : q ≠ 0)] at hh
    exact hq (by simpa only [pow_two] using hh)
  rw [nativeChannelCup_eq, nativeChannelCG_one_basis, quantumInteger_one hd]
  simp only [mul_one, div_one, neg_smul, sub_eq_add_neg]

/-- At q²=1 the upstream totalized coefficient vanishes, leaving the pure tensor b₀₁. -/
theorem nativeChannelCG_one_of_sq_eq_one (hq : q ^ 2 = 1) :
    clebschGordanVector q 1 1 1 1 1 = nativeChannelBasis q (0, 1) := by
  have h1 : quantumInteger q 1 = 0 :=
    (quantumInteger_eq_zero_iff (Fact.out : q ≠ 0) 1).mpr (by simpa using hq)
  rw [nativeChannelCG_one_basis, h1]
  simp

/-- The comparison fails exactly at the totalized q=±1 endpoints. -/
theorem nativeChannelCup_eq_clebschGordanVector_one_iff :
    nativeChannelCup q = clebschGordanVector q 1 1 1 1 1 ↔ q ^ 2 ≠ 1 := by
  constructor
  · intro h hq
    have hc := congrFun (congrArg (nativeChannelCoordinates q) h) (1, 0)
    rw [nativeChannelCup_coordinates, nativeChannelCG_one_of_sq_eq_one q hq] at hc
    simp only [nativeChannelCoordinates, Basis.equivFun_self] at hc
    have hz : q = 0 := by
      simpa [channelCupCoordinates] using hc
    exact (Fact.out : q ≠ 0) hz
  · exact nativeChannelCup_eq_clebschGordanVector_one_of_sq_ne_one q

end TauCeti.UqSl2
