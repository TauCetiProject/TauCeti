/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Processes indexed by the integers that do not move before a time

A process `X : ℤ → Ω → E` with `X (k + 1) = X k` almost everywhere at all times `k < n` is
almost everywhere constant on the past `{k ≤ n}`. If it has an almost everywhere limit
`L` at `-∞`, then this constant is the limit: `X n = L` almost everywhere
(`TauCeti.ae_eq_of_tendsto_atBot`). This identifies the value at a time before which a process
indexed by `ℤ` was started with its limit at `-∞`, for instance for a process indexed by `ℕ`
extended by its initial value before time `0`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [TopologicalSpace E] [T2Space E]

/-- A process indexed by `ℤ` that does not move almost everywhere before time `n` is almost
everywhere equal at time `n` to its almost everywhere limit at `-∞`. -/
theorem ae_eq_of_tendsto_atBot {X : ℤ → Ω → E} {L : Ω → E} {n : ℤ}
    (hX : ∀ k < n, X (k + 1) =ᵐ[μ] X k) (hL : ∀ᵐ ω ∂μ, Tendsto (X · ω) atBot (𝓝 (L ω))) :
    X n =ᵐ[μ] L := by
  have h : ∀ᵐ ω ∂μ, ∀ k : ℤ, k < n → X (k + 1) ω = X k ω := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : k < n
    · exact (hX k hk).mono fun ω hω _ ↦ hω
    · exact ae_of_all _ fun ω h ↦ absurd h hk
  filter_upwards [h, hL] with ω h₁ h₂
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h₂
  filter_upwards [eventually_le_atBot n] with k hk
  induction k, hk using Int.leInductionDown with
  | base => rfl
  | pred k hk ih => rw [ih, ← h₁ (k - 1) (by omega), sub_add_cancel]

end TauCeti
