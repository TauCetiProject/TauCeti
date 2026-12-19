/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.QuantumGroups.UqSl2.Channel.Cap.Quotient
import Mathlib.Tactic.Abel

/-!
# Splitting the native tensor into its trivial summand and raw cap kernel

The raw cap coordinate and normalized cup give an actual UqSl2-linear product
equivalence, with the original tensor recovered by adding the two components.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The kernel component subtracts the normalized cup lift of the raw cap coordinate. -/
@[expose] def nativeChannelCapKernelMap (hq : q ^ 2 + 1 ≠ 0) :
    NativeChannelTensor q →ₗ[UqSl2 q] LinearMap.ker (nativeChannelCapMap q) :=
  (LinearMap.id - (nativeChannelSplitCupMap q).comp (nativeChannelCapMap q)).codRestrict _
    (fun v => by
      rw [LinearMap.mem_ker]
      change nativeChannelCapMap q
        (v - nativeChannelSplitCupMap q (nativeChannelCapMap q v)) = 0
      rw [map_sub, nativeChannelCapMap_splitCupMap q hq, sub_self])

/-- The kernel component retains its original tensor coordinates. -/
@[simp] theorem nativeChannelCapKernelMap_coe (hq : q ^ 2 + 1 ≠ 0)
    (v : NativeChannelTensor q) :
    (nativeChannelCapKernelMap q hq v : NativeChannelTensor q) =
      v - nativeChannelSplitCupMap q (nativeChannelCapMap q v) := rfl

/-- The tensor is UqSl2-linearly the actual trivial module times the raw cap kernel. -/
@[expose] def nativeChannelTrivialSplittingEquiv (hq : q ^ 2 + 1 ≠ 0) :
    NativeChannelTensor q ≃ₗ[UqSl2 q]
      Trivial ℂ (UqSl2 q) × LinearMap.ker (nativeChannelCapMap q) where
  toLinearMap := (nativeChannelCapMap q).prod (nativeChannelCapKernelMap q hq)
  invFun p := nativeChannelSplitCupMap q p.1 + p.2
  left_inv v := by
    change nativeChannelSplitCupMap q (nativeChannelCapMap q v) +
      (v - nativeChannelSplitCupMap q (nativeChannelCapMap q v)) = v
    abel
  right_inv p := by
    apply Prod.ext
    · change nativeChannelCapMap q (nativeChannelSplitCupMap q p.1 + p.2) = p.1
      rw [map_add, nativeChannelCapMap_splitCupMap q hq, p.2.property, add_zero]
    · apply Subtype.ext
      change nativeChannelSplitCupMap q p.1 + p.2 -
        nativeChannelSplitCupMap q
          (nativeChannelCapMap q (nativeChannelSplitCupMap q p.1 + p.2)) = p.2
      rw [map_add, nativeChannelCapMap_splitCupMap q hq, p.2.property, add_zero]
      abel

/-- The first splitting coordinate is the actual raw cap morphism. -/
@[simp] theorem nativeChannelTrivialSplittingEquiv_fst (hq : q ^ 2 + 1 ≠ 0)
    (v : NativeChannelTensor q) :
    (nativeChannelTrivialSplittingEquiv q hq v).1 = nativeChannelCapMap q v := rfl

/-- The second splitting coordinate is the original tensor minus its normalized cup lift. -/
@[simp] theorem nativeChannelTrivialSplittingEquiv_snd_coe (hq : q ^ 2 + 1 ≠ 0)
    (v : NativeChannelTensor q) :
    ((nativeChannelTrivialSplittingEquiv q hq v).2 : NativeChannelTensor q) =
      v - nativeChannelSplitCupMap q (nativeChannelCapMap q v) := rfl

/-- The inverse splitting adds the normalized trivial vector and original kernel tensor. -/
@[simp] theorem nativeChannelTrivialSplittingEquiv_symm_apply (hq : q ^ 2 + 1 ≠ 0)
    (p : Trivial ℂ (UqSl2 q) × LinearMap.ker (nativeChannelCapMap q)) :
    (nativeChannelTrivialSplittingEquiv q hq).symm p =
      nativeChannelSplitCupMap q p.1 + p.2 := rfl

end TauCeti.UqSl2
