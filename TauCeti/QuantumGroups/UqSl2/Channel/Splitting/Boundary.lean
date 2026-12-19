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
  simp [nativeChannelCup_coordinates, channelCupCoordinates] at hz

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

/-- Raw cap evaluation is injective on the actual cup line exactly off the zero eigenvalue. -/
theorem nativeChannelCupCap_injective_iff :
    Function.Injective ((nativeChannelCap q).domRestrict
      (Submodule.span ℂ {nativeChannelCup q})) ↔ q ^ 2 + 1 ≠ 0 := by
  constructor
  · intro hi hz
    let a : Submodule.span ℂ {nativeChannelCup q} :=
      ⟨nativeChannelCup q, Submodule.subset_span (by simp)⟩
    have he : (nativeChannelCap q).domRestrict _ a =
        (nativeChannelCap q).domRestrict (Submodule.span ℂ {nativeChannelCup q}) 0 := by
      change nativeChannelCap q (nativeChannelCup q) = nativeChannelCap q 0
      rw [nativeChannelCap_cup, hz, map_zero]
    exact nativeChannelCup_ne_zero q
      (congrArg (fun v : Submodule.span ℂ {nativeChannelCup q} =>
        (v : NativeChannelTensor q)) (hi he))
  · exact nativeChannelCupCap_injective q

/-- Raw cap evaluation covers every scalar on the actual cup line
exactly off the zero eigenvalue. -/
theorem nativeChannelCupCap_surjective_iff :
    Function.Surjective ((nativeChannelCap q).domRestrict
      (Submodule.span ℂ {nativeChannelCup q})) ↔ q ^ 2 + 1 ≠ 0 := by
  constructor
  · intro hs hz
    have hline : Submodule.span ℂ {nativeChannelCup q} ≤
        LinearMap.ker (nativeChannelCap q) := by
      apply Submodule.span_le.mpr
      intro v hv
      have hv' : v = nativeChannelCup q := by simpa using hv
      change nativeChannelCap q v = 0
      rw [hv', nativeChannelCap_cup, hz]
    obtain ⟨a, ha⟩ := hs 1
    have hzero : nativeChannelCap q a = 0 := LinearMap.mem_ker.mp (hline a.property)
    exact zero_ne_one (hzero.symm.trans ha)
  · exact nativeChannelCupCap_surjective q

end TauCeti.UqSl2
