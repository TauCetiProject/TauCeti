/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.QuantumGroups.UqSl2.Channel.Native

/-!
# Cup and cap as morphisms of the actual trivial representation

The raw native cup embeds the existing bialgebra trivial module into the tensor
square. The raw cap is an intertwiner back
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
    -- Expose exactly the `toFun` defined above in the LinearMap structure field.
    -- The Uq action is then proved by the counit and native cup lemmas below.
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
    -- Expose exactly the `toFun` defined above, before applying `trivialEquiv`.
    -- Equivariance follows from its action formula and `nativeChannelCap_smul`.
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
  have hc := congrArg ((nativeChannelBasis q).equivFun) h
  simpa [nativeChannelCupMap_apply, map_smul, nativeChannelCup_coordinates,
    -Module.Basis.equivFun_apply] using congrFun hc (0, 1)

/-- Cup followed by cap is multiplication by the original channel eigenvalue. -/
theorem nativeChannelCapMap_cupMap (z : Trivial ℂ (UqSl2 q)) :
    nativeChannelCapMap q (nativeChannelCupMap q z) = (q ^ 2 + 1) • z := by
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  rw [nativeChannelCapMap_apply, nativeChannelCupMap_apply, map_smul,
    nativeChannelCap_cup, map_smul]
  simp [smul_eq_mul, mul_comm]

end TauCeti.UqSl2
