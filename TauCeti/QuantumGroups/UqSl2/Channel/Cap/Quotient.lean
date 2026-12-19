/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.QuantumGroups.UqSl2.Channel.Trivial.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The raw cap quotient as the actual trivial representation

The raw cap is surjective at every nonzero parameter. Its kernel quotient is
therefore the existing trivial quantum-group module, including at repeated roots.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The raw cap is surjective without dividing by the channel eigenvalue. -/
theorem nativeChannelCapMap_surjective : Function.Surjective (nativeChannelCapMap q) := by
  intro z
  refine ⟨trivialEquiv ℂ (UqSl2 q) z • nativeChannelBasis q (0, 1), ?_⟩
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  rw [nativeChannelCapMap_apply, map_smul, nativeChannelCap_basis]
  simp [channelCupCoordinates]

/-- The raw cap kernel retains its original contraction equation at every parameter. -/
theorem mem_nativeChannelCapMap_ker_iff (v : NativeChannelTensor q) :
    v ∈ LinearMap.ker (nativeChannelCapMap q) ↔ nativeChannelCap q v = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h' := congrArg (trivialEquiv ℂ (UqSl2 q)) h
    simpa only [nativeChannelCapMap_apply, map_zero] using h'
  · intro h
    apply (trivialEquiv ℂ (UqSl2 q)).injective
    simpa only [nativeChannelCapMap_apply, map_zero] using h

/-- The kernel quotient is genuinely equivalent to the trivial UqSl2 module. -/
@[expose] def nativeChannelCapQuotientEquiv :
    (NativeChannelTensor q ⧸ LinearMap.ker (nativeChannelCapMap q)) ≃ₗ[UqSl2 q]
      Trivial ℂ (UqSl2 q) :=
  (nativeChannelCapMap q).quotKerEquivOfSurjective (nativeChannelCapMap_surjective q)

/-- The quotient equivalence evaluates a tensor class using its original raw cap. -/
@[simp] theorem nativeChannelCapQuotientEquiv_mk (v : NativeChannelTensor q) :
    nativeChannelCapQuotientEquiv q (Submodule.Quotient.mk v) =
      nativeChannelCapMap q v :=
  (nativeChannelCapMap q).quotKerEquivOfSurjective_apply_mk _ v

/-- At a repeated root, the entire injective raw cup image lies in the cap kernel. -/
theorem nativeChannelCupMap_range_le_capMap_ker (hq : q ^ 2 = -1) :
    LinearMap.range (nativeChannelCupMap q) ≤ LinearMap.ker (nativeChannelCapMap q) := by
  rintro v ⟨z, rfl⟩
  rw [LinearMap.mem_ker, nativeChannelCapMap_cupMap, hq]
  simp

end TauCeti.UqSl2
