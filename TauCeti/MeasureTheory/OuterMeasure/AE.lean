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
import Mathlib.Topology.Sequences

/-!
# Almost everywhere inequalities and limits

Almost everywhere inequalities pass to almost everywhere limits along countably generated
filters in spaces with a closed order relation. The inequalities need only hold frequently,
so the result also applies to subsequences used in integral limit arguments. In particular, an
almost everywhere bound `g ≤ C (f + δ)` for every `δ = 1/(k + 1)` gives `g ≤ C f` almost
everywhere, and the constants `K` with `g ≤ K f` almost everywhere form a closed set
(`TauCeti.isClosed_setOf_ae_le_mul`).

A property holding almost everywhere holds at every point of positive mass
(`Filter.Eventually.self_of_ae_of_measure_singleton_ne_zero`), and almost every point lies in
none of the null sets of a countable family (`TauCeti.ae_forall_notMem_of_measure_eq_zero`). A
property that weakens as a parameter `ε` grows and holds almost everywhere for each `0 < ε < 1`
holds almost everywhere for all `ε > 0` at once (`TauCeti.ae_forall_pos_of_forall_mem_Ioo`).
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

/-- A property `p a ε` that only weakens as `ε` grows and holds almost everywhere for each
`0 < ε < 1` holds almost everywhere for all `ε > 0` at once. -/
theorem ae_forall_pos_of_forall_mem_Ioo {p : α → ℝ → Prop}
    (hmono : ∀ a ε ε', ε ≤ ε' → p a ε → p a ε') (h : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ a ∂μ, p a ε) :
    ∀ᵐ a ∂μ, ∀ ε > 0, p a ε := by
  have hk (k : ℕ) : ∀ᵐ a ∂μ, p a (1 / ((k : ℝ) + 2)) := by
    refine h _ ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  filter_upwards [ae_all_iff.2 hk] with a ha ε hε
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  refine hmono a _ _ ?_ (ha k)
  calc 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hkε.le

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

/-- The constants `K` with `b ≤ K c` almost everywhere form a closed set. -/
theorem isClosed_setOf_ae_le_mul (b c : α → ℝ) : IsClosed {K : ℝ | ∀ᵐ x ∂μ, b x ≤ K * c x} := by
  refine IsSeqClosed.isClosed fun u K hu hK ↦ ?_
  filter_upwards [ae_all_iff.2 hu] with x hx
  exact ge_of_tendsto' (hK.mul_const (c x)) hx

end TauCeti
