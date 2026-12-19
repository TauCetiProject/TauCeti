/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.QuantumGroups.UqSl2.Channel.Cap.Quotient
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic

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

private theorem nativeChannel_root_sub_inv_ne_zero (hq : q ^ 2 = -1) : q - q⁻¹ ≠ 0 := by
  intro h
  have hs : q ^ 2 = 1 := by
    calc
      q ^ 2 = q * q := pow_two q
      _ = q * q⁻¹ := congrArg (q * ·) (sub_eq_zero.mp h)
      _ = 1 := mul_inv_cancel₀ (Fact.out : q ≠ 0)
  norm_num [hq] at hs

/-- At a repeated root the raw cup is the raising image of the lowest tensor vector. -/
theorem nativeChannel_e_basis_one_one_eq_cup (hq : q ^ 2 = -1) :
    e q • nativeChannelBasis q (1, 1) = nativeChannelCup q := by
  have hi : q⁻¹ = -q := by
    apply (mul_left_cancel₀ (Fact.out : q ≠ 0))
    rw [mul_inv_cancel₀ (Fact.out : q ≠ 0), mul_neg, ← pow_two, hq]
    norm_num
  rw [nativeChannelBasis_apply, e_smul_tmul]
  simp [LadderModule.e_smul_basis, LadderModule.k_smul_basis,
    (show LadderModule.vec q 1 1 0 = LadderModule.basis q 1 1 0 from
      LadderModule.vec_coe (0 : Fin 2)), quantumInteger_one
        (nativeChannel_root_sub_inv_ne_zero q hq), hi, ← nativeChannelBasis_apply,
    ← smul_tmul', nativeChannelCup_eq, sub_eq_add_neg]

/-- The lowest tensor vector also lies in the actual raw cap kernel. -/
theorem nativeChannelBasis_one_one_mem_capMap_ker :
    nativeChannelBasis q (1, 1) ∈ LinearMap.ker (nativeChannelCapMap q) := by
  rw [mem_nativeChannelCapMap_ker_iff, nativeChannelCap_basis]
  simp [channelCupCoordinates]

/-- The actual trivial module embeds into the cap kernel at the repeated root. -/
@[expose] def nativeChannelCapKernelCupMap (hq : q ^ 2 = -1) :
    Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] LinearMap.ker (nativeChannelCapMap q) :=
  (nativeChannelCupMap q).codRestrict _ (fun z =>
    nativeChannelCupMap_range_le_capMap_ker q hq ⟨z, rfl⟩)

/-- The repeated-root cup embedding remains injective inside the actual kernel. -/
theorem nativeChannelCapKernelCupMap_injective (hq : q ^ 2 = -1) :
    Function.Injective (nativeChannelCapKernelCupMap q hq) := by
  intro z w h
  exact nativeChannelCupMap_injective q (congrArg Subtype.val h)

/-- The embedded trivial generator is a raising image of a vector in the actual kernel. -/
theorem nativeChannelCapKernelCupMap_generator_eq_e (hq : q ^ 2 = -1) :
    nativeChannelCapKernelCupMap q hq ((trivialEquiv ℂ (UqSl2 q)).symm 1) =
      e q • (⟨nativeChannelBasis q (1, 1), nativeChannelBasis_one_one_mem_capMap_ker q⟩ :
        LinearMap.ker (nativeChannelCapMap q)) := by
  apply Subtype.ext
  change nativeChannelCupMap q _ = e q • nativeChannelBasis q (1, 1)
  rw [nativeChannel_e_basis_one_one_eq_cup q hq]
  simp

/-- Every actual map back to the trivial module kills the embedded cup generator. -/
theorem nativeChannelCapKernelCupMap_generator_killed (hq : q ^ 2 = -1)
    (s : LinearMap.ker (nativeChannelCapMap q) →ₗ[UqSl2 q] Trivial ℂ (UqSl2 q)) :
    s (nativeChannelCapKernelCupMap q hq ((trivialEquiv ℂ (UqSl2 q)).symm 1)) = 0 := by
  rw [nativeChannelCapKernelCupMap_generator_eq_e, s.map_smul]
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  simp [trivialEquiv_smul, ← counit_apply]

/-- The genuine cup embedding has no quantum-group-linear left inverse at a repeated root. -/
theorem nativeChannelCapKernelCupMap_comp_ne_id (hq : q ^ 2 = -1)
    (s : LinearMap.ker (nativeChannelCapMap q) →ₗ[UqSl2 q] Trivial ℂ (UqSl2 q)) :
    s.comp (nativeChannelCapKernelCupMap q hq) ≠ LinearMap.id := by
  intro h
  have hh := LinearMap.congr_fun h ((trivialEquiv ℂ (UqSl2 q)).symm 1)
  have hz := nativeChannelCapKernelCupMap_generator_killed q hq s
  have hc := congrArg (trivialEquiv ℂ (UqSl2 q)) (hz.symm.trans hh)
  simp at hc

/-- The actual cap kernel is not semisimple at either primitive fourth root. -/
theorem nativeChannelCapMap_ker_not_isSemisimpleModule (hq : q ^ 2 = -1) :
    ¬IsSemisimpleModule (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)) := by
  intro h
  let := h
  obtain ⟨s, hs⟩ := IsSemisimpleModule.extension_property
    (nativeChannelCapKernelCupMap q hq) (nativeChannelCapKernelCupMap_injective q hq)
    (LinearMap.id : Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] Trivial ℂ (UqSl2 q))
  exact nativeChannelCapKernelCupMap_comp_ne_id q hq s hs

end TauCeti.UqSl2
