/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The finite set of nonempty prefixes of a list

The nonempty prefixes of a list `l` are the lists `l.take k` for `1 ≤ k ≤ |l|`, so they form the
finite set `(Finset.Icc 1 l.length).image l.take` (`List.mem_image_take_Icc_one_length`), and
there are exactly `|l|` of them (`List.card_image_take_Icc_one_length`).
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

end List
