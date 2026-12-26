/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Limits of integer powers

In an Archimedean ordered field, for a base `b > 1` the integer powers `b ^ n` tend to `∞` as
`n → ∞` and to `0` as `n → -∞` along the integers. These are the scales `2^j`, `j ∈ ℤ`, of
homogeneous dyadic decompositions. For a base `0 ≤ b < 1` the integer powers `b ^ n` tend to `0` as
`n → ∞`.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Archimedean 𝕜] {b : 𝕜}

/-- For `b > 1`, `b ^ n → ∞` as `n → ∞` along the integers. -/
theorem tendsto_zpow_atTop_atTop_of_one_lt (hb : 1 < b) :
    Tendsto (fun n : ℤ ↦ b ^ n) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun x ↦ ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hb
  refine ⟨n, fun m hm ↦ hn.le.trans ?_⟩
  simpa only [zpow_natCast] using zpow_right_mono₀ hb.le hm

/-- For `b > 1`, `b ^ n → 0` as `n → -∞` along the integers. -/
theorem tendsto_zpow_atBot_nhds_zero_of_one_lt [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    (hb : 1 < b) : Tendsto (fun n : ℤ ↦ b ^ n) atBot (𝓝 0) := by
  simpa only [Function.comp_def, zpow_neg, inv_inv, neg_neg] using
    tendsto_inv_atTop_zero.comp
      ((tendsto_zpow_atTop_atTop_of_one_lt hb).comp tendsto_neg_atBot_atTop)

/-- For `b > 1`, `b ^ n → 0` from above as `n → -∞` along the integers. -/
theorem tendsto_zpow_atBot_nhdsGT_zero_of_one_lt [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    (hb : 1 < b) : Tendsto (fun n : ℤ ↦ b ^ n) atBot (𝓝[>] 0) := by
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_zpow_atBot_nhds_zero_of_one_lt hb,
    .of_forall fun n ↦ zpow_pos (zero_lt_one.trans hb) n⟩

/-- For `0 ≤ b < 1`, `b ^ n → 0` as `n → ∞` along the integers. -/
theorem tendsto_zpow_atTop_nhds_zero_of_lt_one [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) : Tendsto (fun n : ℤ ↦ b ^ n) atTop (𝓝 0) := by
  rcases hb₀.eq_or_lt with rfl | hb₀
  · exact tendsto_const_nhds.congr'
      ((eventually_ne_atTop 0).mono fun n hn ↦ (zero_zpow n hn).symm)
  simpa only [Function.comp_def, inv_zpow', neg_neg] using
    (tendsto_zpow_atBot_nhds_zero_of_one_lt ((one_lt_inv₀ hb₀).2 hb₁)).comp tendsto_neg_atTop_atBot

/-- For `0 ≤ b < 1` and an integer `k`, `b ^ (k + n) → 0` as `n → ∞` along the natural numbers. -/
theorem tendsto_zpow_add_natCast_atTop_nhds_zero_of_lt_one [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ b ^ (k + (n : ℤ))) atTop (𝓝 0) :=
  (tendsto_zpow_atTop_nhds_zero_of_lt_one hb₀ hb₁).comp
    (tendsto_atTop_add_const_left atTop k tendsto_natCast_atTop_atTop)

end TauCeti
