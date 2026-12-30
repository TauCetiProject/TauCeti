/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Continuity in time via lower integrals

`TauCeti.IsL1ContinuousOn u s μ` asks that the lower integral of the norm of the difference
between time slices tend to zero as the times approach one another within `s` at each fixed
time in `s`. For integrable differences this measures their `L¹` norms. The predicate itself
requires neither measurability nor integrability.

`TauCeti.isL1ContinuousOn_of_lintegral_enorm_sub_le` proves this convergence from a modulus
bounding the lower integrals.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem A.11, p. 437.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [SeminormedAddGroup E] {u : ℝ → α → E} {s s' : Set ℝ}

/-- For each `t₀ ∈ s`, the lower integral `∫⁻ x, ‖u t x - u t₀ x‖ₑ ∂μ` tends to zero as
`t → t₀` within `s`. -/
def IsL1ContinuousOn (u : ℝ → α → E) (s : Set ℝ) (μ : Measure α := by volume_tac) : Prop :=
  ∀ t₀ ∈ s, Tendsto (fun t => ∫⁻ x, ‖u t x - u t₀ x‖ₑ ∂μ) (𝓝[s] t₀) (𝓝 0)

/-- The defining property of `TauCeti.IsL1ContinuousOn`. -/
theorem isL1ContinuousOn_iff : IsL1ContinuousOn u s μ ↔
    ∀ t₀ ∈ s, Tendsto (fun t => ∫⁻ x, ‖u t x - u t₀ x‖ₑ ∂μ) (𝓝[s] t₀) (𝓝 0) :=
  Iff.rfl

/-- The lower-integral condition is vacuous on the empty set. -/
@[simp]
theorem isL1ContinuousOn_empty : IsL1ContinuousOn u ∅ μ :=
  fun _ h => h.elim

/-- The lower-integral condition passes to subsets of times. -/
theorem IsL1ContinuousOn.mono (h : IsL1ContinuousOn u s μ) (hs : s' ⊆ s) :
    IsL1ContinuousOn u s' μ :=
  fun t₀ ht₀ => (h t₀ (hs ht₀)).mono_left (nhdsWithin_mono t₀ hs)

/-- Replacing each time slice in `s` by an a.e. equal function preserves L¹ continuity. -/
theorem IsL1ContinuousOn.congr_ae {v : ℝ → α → E} (h : IsL1ContinuousOn u s μ)
    (huv : ∀ t ∈ s, u t =ᵐ[μ] v t) : IsL1ContinuousOn v s μ := by
  intro t₀ ht₀
  refine (h t₀ ht₀).congr' (eventually_mem_nhdsWithin.mono fun t ht => lintegral_congr_ae ?_)
  filter_upwards [huv t ht, huv t₀ ht₀] with x hx hx₀
  rw [hx, hx₀]

/-- L¹ continuity passes to any smaller measure, in particular to a restriction of `μ`. -/
theorem IsL1ContinuousOn.mono_measure {ν : Measure α} (h : IsL1ContinuousOn u s μ)
    (hν : ν ≤ μ) : IsL1ContinuousOn u s ν :=
  fun t₀ ht₀ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h t₀ ht₀)
    (fun _ => zero_le) (fun _ => lintegral_mono' hν le_rfl)

/-- A modulus bounding the lower integrals of time differences gives `IsL1ContinuousOn`
when `ω 0 = 0` and `ω h → 0` as `h → 0⁺`. -/
theorem isL1ContinuousOn_of_lintegral_enorm_sub_le {ω : ℝ → ℝ≥0∞}
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    (h : ∀ t₀ ∈ s, ∀ t ∈ s, ∫⁻ x, ‖u t x - u t₀ x‖ₑ ∂μ ≤ ω |t - t₀|) :
    IsL1ContinuousOn u s μ := fun t₀ ht₀ => by
  have hdist : Tendsto (fun t => |t - t₀|) (𝓝[s] t₀) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t => abs_nonneg (t - t₀)⟩
    simpa using ((continuous_sub_right t₀).abs.tendsto t₀).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hω.comp hdist)
    (.of_forall fun _ => zero_le) (eventually_mem_nhdsWithin.mono fun t ht => h t₀ ht₀ t ht)

end TauCeti
