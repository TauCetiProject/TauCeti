/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.QuantumGroups.UqSl2.Channel.Cap.Quotient
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The actual cup and cap filtration at repeated roots

The raw cup image is a nonzero proper submodule of the raw cap kernel at q²=-1.
The cap kernel is itself proper in the native tensor, so it is not a simple module.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The highest tensor basis vector belongs to the genuine raw cap kernel. -/
theorem nativeChannelBasis_zero_zero_mem_capMap_ker :
    nativeChannelBasis q (0, 0) ∈ LinearMap.ker (nativeChannelCapMap q) := by
  rw [mem_nativeChannelCapMap_ker_iff, nativeChannelCap_basis]
  simp [channelCupCoordinates]

/-- The highest tensor basis vector cannot lie in the raw cup image. -/
theorem nativeChannelBasis_zero_zero_not_mem_cupMap_range :
    nativeChannelBasis q (0, 0) ∉ LinearMap.range (nativeChannelCupMap q) := by
  rintro ⟨z, hz⟩
  have hc := congrArg (fun v => nativeChannelCoordinates q v (0, 0)) hz
  have hb : nativeChannelCoordinates q (nativeChannelBasis q (0, 0)) (0, 0) = 1 := by
    rw [nativeChannelCoordinates, Module.Basis.equivFun_self]
    simp
  rw [nativeChannelCupMap_apply, map_smul, nativeChannelCup_coordinates, hb] at hc
  simp [channelCupCoordinates] at hc

/-- The genuine raw cup image is nonzero at every nonzero parameter. -/
theorem nativeChannelCupMap_range_ne_bot :
    LinearMap.range (nativeChannelCupMap q) ≠ ⊥ := by
  intro h
  have hz : nativeChannelCupMap q ((trivialEquiv ℂ (UqSl2 q)).symm 1) = 0 := by
    have hm := LinearMap.mem_range_self (nativeChannelCupMap q)
      ((trivialEquiv ℂ (UqSl2 q)).symm 1)
    rw [h, Submodule.mem_bot] at hm
    exact hm
  have hi := nativeChannelCupMap_injective q
    (hz.trans (map_zero (nativeChannelCupMap q)).symm)
  have hc := congrArg (trivialEquiv ℂ (UqSl2 q)) hi
  simp at hc

/-- At a repeated root the actual cup image is strictly smaller than the cap kernel. -/
theorem nativeChannelCupMap_range_lt_capMap_ker (hq : q ^ 2 = -1) :
    LinearMap.range (nativeChannelCupMap q) < LinearMap.ker (nativeChannelCapMap q) := by
  refine lt_of_le_of_ne (nativeChannelCupMap_range_le_capMap_ker q hq) ?_
  intro h
  apply nativeChannelBasis_zero_zero_not_mem_cupMap_range q
  rw [h]
  exact nativeChannelBasis_zero_zero_mem_capMap_ker q

/-- Surjectivity of the nonzero raw cap makes its genuine kernel proper. -/
theorem nativeChannelCapMap_ker_lt_top :
    LinearMap.ker (nativeChannelCapMap q) < ⊤ := by
  refine lt_top_iff_ne_top.mpr ?_
  intro h
  have hm : nativeChannelBasis q (0, 1) ∈ LinearMap.ker (nativeChannelCapMap q) := by
    rw [h]
    exact Submodule.mem_top
  rw [mem_nativeChannelCapMap_ker_iff, nativeChannelCap_basis] at hm
  simp [channelCupCoordinates] at hm

/-- The actual repeated-root cap kernel is not a simple quantum-group module. -/
theorem nativeChannelCapMap_ker_not_isSimpleModule (hq : q ^ 2 = -1) :
    ¬IsSimpleModule (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)) := by
  intro h
  have ha := isSimpleModule_iff_isAtom.mp h
  exact nativeChannelCupMap_range_ne_bot q
    (ha.2 _ (nativeChannelCupMap_range_lt_capMap_ker q hq))

end TauCeti.UqSl2
