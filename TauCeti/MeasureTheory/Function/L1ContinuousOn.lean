/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Continuity in time with values in `L¹`

A function `u : ℝ → α → E` of time and space is continuous in time with values in `L¹` on a set
`s` of times, `TauCeti.IsL1ContinuousOn u s`, when `∫⁻ x, ‖u t x - u t₀ x‖ₑ → 0` as `t → t₀`
within `s`, for every `t₀ ∈ s`. The distance is an extended integral, so the slices `u t` need not
be integrable themselves, only close to each other.

## Main definitions

* `TauCeti.IsL1ContinuousOn u s`: `u` is continuous in time with values in `L¹` on `s`.

## Main results

* `TauCeti.isL1ContinuousOn_of_lintegral_enorm_sub_le`: an `L¹` modulus of continuity in time
  gives continuity with values in `L¹`.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem A.11, p. 437.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {α E : Type*} [MeasureSpace α] [SeminormedAddGroup E] {u : ℝ → α → E} {s s' : Set ℝ}

/-- A function `u` of time and space is continuous in time with values in `L¹` on the set `s` of
times: for every `t₀ ∈ s`, `∫⁻ x, ‖u t x - u t₀ x‖ₑ → 0` as `t → t₀` within `s`. The slices need
not be integrable, only their differences small. -/
def IsL1ContinuousOn (u : ℝ → α → E) (s : Set ℝ) : Prop :=
  ∀ t₀ ∈ s, Tendsto (fun t => ∫⁻ x, ‖u t x - u t₀ x‖ₑ) (𝓝[s] t₀) (𝓝 0)

/-- The defining property of `TauCeti.IsL1ContinuousOn`. -/
theorem isL1ContinuousOn_iff : IsL1ContinuousOn u s ↔
    ∀ t₀ ∈ s, Tendsto (fun t => ∫⁻ x, ‖u t x - u t₀ x‖ₑ) (𝓝[s] t₀) (𝓝 0) :=
  Iff.rfl

/-- Every function is continuous in time with values in `L¹` on the empty set. -/
@[simp]
theorem isL1ContinuousOn_empty : IsL1ContinuousOn u ∅ :=
  fun _ h => h.elim

/-- Continuity in time with values in `L¹` passes to subsets of times. -/
theorem IsL1ContinuousOn.mono (h : IsL1ContinuousOn u s) (hs : s' ⊆ s) :
    IsL1ContinuousOn u s' :=
  fun t₀ ht₀ => (h t₀ (hs ht₀)).mono_left (nhdsWithin_mono t₀ hs)

/-- **An `L¹` modulus of continuity gives continuity in time with values in `L¹`.** If
`∫⁻ x, ‖u t x - u t₀ x‖ₑ ≤ ω |t - t₀|` for all `t₀, t ∈ s`, where `ω h → 0` as `h → 0⁺`, then
`u` is continuous in time with values in `L¹` on `s`. -/
theorem isL1ContinuousOn_of_lintegral_enorm_sub_le {ω : ℝ → ℝ≥0∞}
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    (h : ∀ t₀ ∈ s, ∀ t ∈ s, ∫⁻ x, ‖u t x - u t₀ x‖ₑ ≤ ω |t - t₀|) :
    IsL1ContinuousOn u s := fun t₀ ht₀ => by
  have hdist : Tendsto (fun t => |t - t₀|) (𝓝[s] t₀) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t => abs_nonneg (t - t₀)⟩
    simpa using ((continuous_sub_right t₀).abs.tendsto t₀).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hω.comp hdist)
    (.of_forall fun _ => zero_le) (eventually_mem_nhdsWithin.mono fun t ht => h t₀ ht₀ t ht)

end TauCeti
