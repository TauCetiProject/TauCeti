/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.CountableSeparating
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Essential suprema of families of functions

Let `H` be a nonempty family of almost everywhere measurable functions with values in a
second-countable linear order, for an s-finite measure. If every sequence of elements of `H` is
almost everywhere dominated by an element of `H`, for instance because `H` is stable under countable
suprema, then `H` has an element which dominates almost everywhere every element of `H`: the
essential supremum of the family is attained. The family may be uncountable, and the exceptional
null set depends on the element of `H`.

## Main results

* `Set.Nonempty.exists_forall_ae_le_of_forall_seq`: existence of an almost everywhere largest
  element of a nonempty family.
-/

public section

open Set TopologicalSpace

namespace MeasureTheory

/-- Let `H` be a nonempty family of almost everywhere measurable functions with values in a
second-countable linear order, such that every sequence in `H` is almost everywhere dominated by an
element of `H`. Then `H` has an almost everywhere largest element, for an s-finite measure. -/
theorem _root_.Set.Nonempty.exists_forall_ae_le_of_forall_seq {α β : Type*} {mα : MeasurableSpace α}
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {μ : Measure α} [SFinite μ] {H : Set (α → β)}
    (hne : H.Nonempty) (hmeas : ∀ f ∈ H, AEMeasurable f μ)
    (hseq : ∀ f : ℕ → α → β, (∀ n, f n ∈ H) → ∃ g ∈ H, ∀ n, f n ≤ᵐ[μ] g) :
    ∃ g ∈ H, ∀ f ∈ H, f ≤ᵐ[μ] g := by
  obtain ⟨f₀, hf₀⟩ := hne
  -- a countable set `D` such that for `a < b` there is `d ∈ D` with `a ≤ d < b`
  obtain ⟨S, hSc, hSr, hS⟩ :=
    (HasCountableSeparatingOn.range_Ioi (X := β) (s := univ)).exists_countable_separating
  let D : Set β := Ioi ⁻¹' S
  have hDc : D.Countable := hSc.preimage Ioi_injective
  have hD {a b : β} (hab : a < b) : ∃ d ∈ D, a ≤ d ∧ d < b := by
    by_contra! h
    refine hab.ne (hS a trivial b trivial fun s hs ↦ ?_)
    obtain ⟨d, rfl⟩ := hSr s hs
    exact ⟨fun had ↦ had.trans hab, fun hdb ↦ not_le.1 fun had ↦ (h d hs had).not_gt hdb⟩
  -- for each `d`, countably many elements of `H` exhaust the events `{d < f}` for `f ∈ H`
  have hex (d : β) : ∃ F ⊆ H, F.Countable ∧ ∀ f ∈ H, ∀ᵐ x ∂μ, d < f x → ∃ g ∈ F, d < g x := by
    obtain ⟨C, hCc, hC⟩ := μ.exists_ae_subset_biUnion_countable_of_nullMeasurableSet
      (fun f : H ↦ {x | d < f.val x}) fun f ↦
        nullMeasurableSet_lt aemeasurable_const (hmeas _ f.property)
    refine ⟨Subtype.val '' C, Subtype.coe_image_subset H C, hCc.image _, fun f hf ↦ ?_⟩
    filter_upwards [hC ⟨f, hf⟩] with x hx hdx
    obtain ⟨g, hgC, hxg⟩ := mem_iUnion₂.1 (hx hdx)
    exact ⟨g, mem_image_of_mem _ hgC, hxg⟩
  choose F hFH hFc hF using hex
  obtain ⟨f, hf⟩ := ((hDc.biUnion fun d _ ↦ hFc d).insert f₀).exists_eq_range (insert_nonempty _ _)
  obtain ⟨g, hgH, hfg⟩ := hseq f fun n ↦ insert_subset hf₀ (iUnion₂_subset fun d _ ↦ hFH d)
    (hf ▸ mem_range_self n)
  refine ⟨g, hgH, fun h hh ↦ ?_⟩
  filter_upwards [ae_all_iff.2 hfg, (ae_ball_iff hDc).2 fun d _ ↦ hF d h hh] with x hfgx hx
  by_contra! hlt
  obtain ⟨d, hdD, hgd, hdh⟩ := hD hlt
  obtain ⟨g', hg', hdg'⟩ := hx d hdD hdh
  obtain ⟨n, rfl⟩ : g' ∈ range f := hf ▸ .inr (mem_iUnion₂.2 ⟨d, hdD, hg'⟩)
  exact (hdg'.trans_le (hfgx n)).not_ge hgd

end MeasureTheory
