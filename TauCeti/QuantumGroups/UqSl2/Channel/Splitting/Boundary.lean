/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Splitting.Basic

/-!
# The sharp boundary for the native cup/kernel splitting

The raw cup is nonzero at every native parameter. Consequently the actual cup
line and cap kernel are complementary exactly when the raw eigenvalue is
nonzero. At a primitive fourth root the cup lies in their nontrivial intersection.
-/

public noncomputable section
namespace TauCeti.UqSl2
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The raw native cup is nonzero, as witnessed by its (0,1) coordinate. -/
theorem nativeChannelCup_ne_zero : nativeChannelCup q ≠ 0 := by
  intro h
  have hz := congrArg (fun v => nativeChannelCoordinates q v (0, 1)) h
  rw [nativeChannelCup_coordinates] at hz
  simpa [channelCupCoordinates] using hz

/-- Complementarity of the actual cup line and cap kernel has the sharp eigenvalue criterion. -/
theorem nativeChannel_isCompl_iff :
    IsCompl (Submodule.span ℂ {nativeChannelCup q}) (LinearMap.ker (nativeChannelCap q)) ↔
      q ^ 2 + 1 ≠ 0 := by
  constructor
  · intro h hz
    have hcup : nativeChannelCup q ∈ LinearMap.ker (nativeChannelCap q) := by
      rw [LinearMap.mem_ker, nativeChannelCap_cup, hz]
    exact nativeChannelCup_ne_zero q
      ((Submodule.disjoint_def.mp h.disjoint) _
        (Submodule.subset_span (by simp)) hcup)
  · exact nativeChannel_isCompl q

end TauCeti.UqSl2
