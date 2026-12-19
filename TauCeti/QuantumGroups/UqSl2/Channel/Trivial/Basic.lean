/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.QuantumGroups.UqSl2.Channel.Splitting.Boundary

/-!
# Cup and cap as morphisms of the actual trivial representation

The raw native cup embeds the existing bialgebra trivial module into the tensor
square, including at primitive fourth roots. The raw cap is an intertwiner back
to that same module; their composite is multiplication by the channel eigenvalue.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The raw cup embeds the actual trivial representation into the native tensor. -/
@[expose] def nativeChannelCupMap :
    Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] NativeChannelTensor q where
  toFun z := trivialEquiv ℂ (UqSl2 q) z • nativeChannelCup q
  map_add' z w := by simp [map_add, add_smul]
  map_smul' x z := by
    change trivialEquiv ℂ (UqSl2 q) (x • z) • nativeChannelCup q =
      x • (trivialEquiv ℂ (UqSl2 q) z • nativeChannelCup q)
    rw [trivialEquiv_smul, ← counit_apply]
    rw [smul_comm x (trivialEquiv ℂ (UqSl2 q) z), nativeChannelCup_smul,
      smul_smul, mul_comm]

/-- The raw cap is a genuine intertwiner to the existing trivial representation. -/
@[expose] def nativeChannelCapMap :
    NativeChannelTensor q →ₗ[UqSl2 q] Trivial ℂ (UqSl2 q) where
  toFun v := (trivialEquiv ℂ (UqSl2 q)).symm (nativeChannelCap q v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' x v := by
    change (trivialEquiv ℂ (UqSl2 q)).symm (nativeChannelCap q (x • v)) =
      x • (trivialEquiv ℂ (UqSl2 q)).symm (nativeChannelCap q v)
    apply (trivialEquiv ℂ (UqSl2 q)).injective
    rw [LinearEquiv.apply_symm_apply, trivialEquiv_smul,
      LinearEquiv.apply_symm_apply, nativeChannelCap_smul, counit_apply]

/-- The cup map retains its original scalar coefficient and native cup vector. -/
@[simp] theorem nativeChannelCupMap_apply (z : Trivial ℂ (UqSl2 q)) :
    nativeChannelCupMap q z = trivialEquiv ℂ (UqSl2 q) z • nativeChannelCup q := rfl

/-- The cap map retains the original raw contraction coordinate. -/
@[simp] theorem nativeChannelCapMap_apply (v : NativeChannelTensor q) :
    trivialEquiv ℂ (UqSl2 q) (nativeChannelCapMap q v) = nativeChannelCap q v :=
  (trivialEquiv ℂ (UqSl2 q)).apply_symm_apply _

/-- The raw cup is an injective module morphism even when the channel eigenvalue vanishes. -/
theorem nativeChannelCupMap_injective : Function.Injective (nativeChannelCupMap q) := by
  intro z w h
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  have hc := congrArg (nativeChannelCoordinates q) h
  simpa [nativeChannelCupMap_apply, map_smul, nativeChannelCup_coordinates,
    channelCupCoordinates] using congrFun hc (0, 1)

/-- Cup followed by cap is multiplication by the original channel eigenvalue. -/
theorem nativeChannelCapMap_cupMap (z : Trivial ℂ (UqSl2 q)) :
    nativeChannelCapMap q (nativeChannelCupMap q z) = (q ^ 2 + 1) • z := by
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  rw [nativeChannelCapMap_apply, nativeChannelCupMap_apply, map_smul,
    nativeChannelCap_cup, map_smul]
  simp [smul_eq_mul, mul_comm]

/-- The normalized cup as an actual module morphism, with the original raw cup coordinates. -/
@[expose] def nativeChannelSplitCupMap :
    Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] NativeChannelTensor q :=
  (q ^ 2 + 1)⁻¹ • nativeChannelCupMap q

/-- Away from the repeated root, the normalized cup is a right inverse to the raw cap map. -/
theorem nativeChannelCapMap_splitCupMap (hq : q ^ 2 + 1 ≠ 0)
    (z : Trivial ℂ (UqSl2 q)) :
    nativeChannelCapMap q (nativeChannelSplitCupMap q z) = z := by
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  rw [nativeChannelCapMap_apply]
  simp only [nativeChannelSplitCupMap, LinearMap.smul_apply, map_smul,
    nativeChannelCupMap_apply, nativeChannelCap_cup, smul_eq_mul]
  calc
    _ = trivialEquiv ℂ (UqSl2 q) z * ((q ^ 2 + 1)⁻¹ * (q ^ 2 + 1)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hq, mul_one]

end TauCeti.UqSl2
