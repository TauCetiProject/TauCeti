/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Data.List.CommonPrefix

/-!
# The finite set of nonempty prefixes of a list

The nonempty prefixes of a list `l` are the lists `l.take k` for `1 ≤ k ≤ |l|`, so they form the
finite set `(Finset.Icc 1 l.length).image l.take` (`List.mem_image_take_Icc_one_length`), and
there are exactly `|l|` of them (`List.card_image_take_Icc_one_length`). Two lists have as many
nonempty prefixes in common as the length of their longest common prefix
(`List.card_image_take_inter_image_take`).
-/

public section

namespace List

variable {α : Type*} [DecidableEq α]

/-- The lists `l.take k` with `1 ≤ k ≤ |l|` are exactly the nonempty prefixes of `l`. -/
theorem mem_image_take_Icc_one_length {l y : List α} :
    y ∈ (Finset.Icc 1 l.length).image l.take ↔ y <+: l ∧ y ≠ [] := by
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    refine ⟨take_prefix k l, fun h ↦ ?_⟩
    have := congrArg length h
    simp only [length_take, length_nil] at this
    omega
  · rintro ⟨hyl, hy⟩
    exact ⟨y.length, ⟨length_pos_iff.2 hy, hyl.length_le⟩, (prefix_iff_eq_take.1 hyl).symm⟩

/-- A list `l` has exactly `|l|` nonempty prefixes `l.take k`, `1 ≤ k ≤ |l|`. -/
theorem card_image_take_Icc_one_length (l : List α) :
    ((Finset.Icc 1 l.length).image l.take).card = l.length := by
  rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have := congrArg length hab
  simp only [length_take] at this
  omega

/-- Two lists `l₁` and `l₂` have exactly `commonPrefixLength l₁ l₂` nonempty prefixes in common. -/
theorem card_image_take_inter_image_take (l₁ l₂ : List α) :
    ((Finset.Icc 1 l₁.length).image l₁.take ∩ (Finset.Icc 1 l₂.length).image l₂.take).card =
      l₁.commonPrefixLength l₂ := by
  have hlen : (l₁.take (l₁.commonPrefixLength l₂)).length = l₁.commonPrefixLength l₂ := by
    simp [commonPrefixLength_le_length_left]
  rw [← hlen, ← card_image_take_Icc_one_length (l₁.take _)]
  congr 1
  ext y
  simp only [Finset.mem_inter, mem_image_take_Icc_one_length]
  refine ⟨fun ⟨⟨h₁, hy⟩, h₂, _⟩ ↦ ⟨?_, hy⟩, fun ⟨h, hy⟩ ↦
    ⟨⟨h.trans (take_prefix _ _), hy⟩, ?_, hy⟩⟩
  · refine prefix_take_iff.2 ⟨h₁, le_commonPrefixLength_iff.2 ⟨h₁.length_le, h₂.length_le, ?_⟩⟩
    rw [← prefix_iff_eq_take.1 h₁, ← prefix_iff_eq_take.1 h₂]
  · rw [take_commonPrefixLength_eq] at h
    exact h.trans (take_prefix _ _)

end List
