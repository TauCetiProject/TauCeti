/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Almost everywhere inequalities and limits

Almost everywhere inequalities pass to almost everywhere limits along countably generated
filters in spaces with a closed order relation. The inequalities need only hold frequently,
so the result also applies to subsequences used in integral limit arguments. In particular, an
almost everywhere bound `g ≤ C (f + δ)` for every `δ = 1/(k + 1)` gives `g ≤ C f` almost
everywhere.

A property holding almost everywhere holds at every point of positive mass
(`Filter.Eventually.self_of_ae_of_measure_singleton_ne_zero`), and almost every point lies in
none of the null sets of a countable family (`TauCeti.ae_forall_notMem_of_measure_eq_zero`). A
function defined piecewise on `Z` agrees almost everywhere with its first branch for a measure
vanishing off `Z`, and with its second branch for a measure vanishing on `Z`
(`TauCeti.ae_piecewise_eq_of_measure_compl_eq_zero`, `TauCeti.ae_piecewise_eq_of_measure_eq_zero`).
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

variable {α : Type*} {M : Type*} [FunLike M (Set α) ℝ≥0∞] [OuterMeasureClass M α] {μ : M} in
/-- A property holding almost everywhere holds at every point of positive mass. -/
theorem Filter.Eventually.self_of_ae_of_measure_singleton_ne_zero {p : α → Prop}
    (h : ∀ᵐ y ∂μ, p y) {x : α} (hx : μ {x} ≠ 0) : p x := by
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.2 hne) (ae_iff.1 h))

namespace TauCeti

variable {α ι M : Type*} [FunLike M (Set α) ℝ≥0∞] [OuterMeasureClass M α] {μ : M} {l : Filter ι}
  [l.IsCountablyGenerated]

/-- Almost every point lies in none of the null sets of a countable family. -/
theorem ae_forall_notMem_of_measure_eq_zero {κ : Type*} [Countable κ] (B : κ → Set α) :
    ∀ᵐ a ∂μ, ∀ i, μ (B i) = 0 → a ∉ B i := by
  refine ae_all_iff.2 fun i ↦ ?_
  by_cases h : μ (B i) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with a ha _ using ha
  · exact .of_forall fun a h' ↦ absurd h' h

/-- A piecewise function equals its first branch almost everywhere for a measure vanishing off the
piece. -/
theorem ae_piecewise_eq_of_measure_compl_eq_zero {Z : Set α} [DecidablePred (· ∈ Z)]
    {β : α → Type*} {f g : (x : α) → β x} (hZ : μ Zᶜ = 0) :
    ∀ᵐ x ∂μ, Z.piecewise f g x = f x := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ] with x hx
  exact Set.piecewise_eq_of_mem _ _ _ (not_not.1 hx)

/-- A piecewise function equals its second branch almost everywhere for a measure vanishing on the
piece. -/
theorem ae_piecewise_eq_of_measure_eq_zero {Z : Set α} [DecidablePred (· ∈ Z)]
    {β : α → Type*} {f g : (x : α) → β x} (hZ : μ Z = 0) :
    ∀ᵐ x ∂μ, Z.piecewise f g x = g x := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ] with x hx
  exact Set.piecewise_eq_of_notMem _ _ _ hx

/-- Almost everywhere inequalities between two families of functions pass to their almost
everywhere limits along a countably generated filter when the order relation is closed.
The inequalities need only hold frequently along the filter. -/
theorem ae_le_of_tendsto_of_tendsto_of_frequently {β : Type*} [TopologicalSpace β] [Preorder β]
    [OrderClosedTopology β] {F₁ F₂ : ι → α → β} {G₁ G₂ : α → β}
    (hlim₁ : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F₁ i x) l (𝓝 (G₁ x)))
    (hlim₂ : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F₂ i x) l (𝓝 (G₂ x)))
    (hF : ∃ᶠ i in l, F₁ i ≤ᵐ[μ] F₂ i) : G₁ ≤ᵐ[μ] G₂ := by
  obtain ⟨u, hu, hle⟩ := exists_seq_forall_of_frequently hF
  filter_upwards [hlim₁, hlim₂, ae_all_iff.2 hle] with x hx₁ hx₂ hle using
    le_of_tendsto_of_tendsto' (hx₁.comp hu) (hx₂.comp hu) hle

/-- **The limit `δ → 0`.** If `g ≤ C (f + δ)` almost everywhere for every `δ = 1/(k + 1)`, then
`g ≤ C f` almost everywhere. -/
theorem ae_le_mul_of_forall_ae_le_mul_add_one_div {f g : α → ℝ} {C : ℝ}
    (h : ∀ k : ℕ, ∀ᵐ x ∂μ, g x ≤ C * (f x + 1 / ((k : ℝ) + 1))) : ∀ᵐ x ∂μ, g x ≤ C * f x := by
  filter_upwards [ae_all_iff.2 h] with x hx
  simpa using ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add _).const_mul C) hx

end TauCeti
