/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Essential suprema of families of functions

Let `H` be a family of almost everywhere measurable functions with values in a second-countable
linear order, for an s-finite measure. If every sequence of elements of `H` is almost everywhere
dominated by an element of `H`, for instance because `H` is stable under countable suprema, then
`H` has an element which dominates almost everywhere every element of `H`: the essential supremum
of the family is attained. The family may be uncountable, and the exceptional null set depends on
the element of `H`.

## Main results

* `MeasureTheory.exists_forall_ae_le_of_forall_seq`: existence of an almost everywhere largest
  element.
-/

public section

open Set TopologicalSpace

namespace MeasureTheory

/-- Let `H` be a nonempty family of almost everywhere measurable functions with values in a
second-countable linear order, such that every sequence in `H` is almost everywhere dominated by an
element of `H`. Then `H` has an almost everywhere largest element, for an s-finite measure. -/
theorem exists_forall_ae_le_of_forall_seq {α β : Type*} {mα : MeasurableSpace α}
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {μ : Measure α} [SFinite μ] {H : Set (α → β)}
    (hne : H.Nonempty) (hmeas : ∀ f ∈ H, AEMeasurable f μ)
    (hseq : ∀ f : ℕ → α → β, (∀ n, f n ∈ H) → ∃ g ∈ H, ∀ n, f n ≤ᵐ[μ] g) :
    ∃ g ∈ H, ∀ f ∈ H, f ≤ᵐ[μ] g := by
  obtain ⟨f₀, hf₀⟩ := hne
  have : Nonempty (α → β) := ⟨f₀⟩
  -- a countable set `D` such that for `a < b` there is `d ∈ D` with `a ≤ d < b`
  obtain ⟨D₀, hD₀c, hD₀⟩ := exists_countable_dense β
  let D : Set β := D₀ ∪ {x | ∃ y, x ⋖ y}
  have hDc : D.Countable := hD₀c.union countable_setOfPred_covBy_right
  have hD {a b : β} (hab : a < b) : ∃ d ∈ D, a ≤ d ∧ d < b := by
    by_cases hcov : a ⋖ b
    · exact ⟨a, .inr ⟨b, hcov⟩, le_rfl, hab⟩
    · obtain ⟨d, hd, had, hdb⟩ := hD₀.exists_mem_open isOpen_Ioo
        ((not_covBy_iff_exists_mem_Ioo hab).1 hcov)
      exact ⟨d, .inl hd, had.le, hdb⟩
  -- for each `d`, countably many elements of `H` exhaust the events `{d < f}` for `f ∈ H`
  have hex (d : β) : ∃ F ⊆ H, F.Countable ∧ ∀ f ∈ H, ∀ᵐ x ∂μ, d < f x → ∃ g ∈ F, d < g x := by
    choose! m hm hfm using hmeas
    obtain ⟨C, hCH, hCc, hC⟩ := Measure.exists_ae_subset_biUnion_countable μ
      (C := (fun f ↦ {x | d < m f x}) '' H)
      (forall_mem_image.2 fun f hf ↦ measurableSet_lt measurable_const (hm f hf))
    have hCH' : ∀ s ∈ C, ∃ f ∈ H, {x | d < m f x} = s := fun s hs ↦ hCH hs
    choose! φ hφH hφ using hCH'
    refine ⟨φ '' C, image_subset_iff.2 hφH, hCc.image φ, fun f hf ↦ ?_⟩
    have hφm : ∀ᵐ x ∂μ, ∀ s ∈ C, φ s x = m (φ s) x :=
      (ae_ball_iff hCc).2 fun s hs ↦ hfm _ (hφH s hs)
    filter_upwards [hC _ (mem_image_of_mem _ hf), hfm f hf, hφm] with x hx hfx hφx hdx
    obtain ⟨s, hsC, hxs⟩ := hx (hfx ▸ hdx)
    refine ⟨φ s, mem_image_of_mem φ hsC, ?_⟩
    rw [hφx s hsC]
    rwa [← hφ s hsC] at hxs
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
