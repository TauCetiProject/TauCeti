/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.WithBotTop
import Mathlib.Order.Interval.Set.WithBotTop

/-!
# Cardinalities of intervals and of sets with an adjoined endpoint

For `a < b` the closed interval `Icc a b` has two more elements than the open interval `Ioo a b`.
No local finiteness is assumed; Mathlib's `Finset.card_Ioo_eq_card_Icc_sub_two` is the version for
locally finite orders.

A subset of `WithBot α` that contains `⊥` has one more element than its part in `α`, and an interval
of `WithBot α` whose elements all come from `α` has as many elements as the corresponding interval
of `α`. The same holds for `WithTop α`.

## Main results

* `Set.encard_Icc_eq_encard_Ioo_add_two`, `Set.ncard_Icc_eq_ncard_Ioo_add_two`: closed and open
  intervals.
* `WithBot.encard_eq_encard_preimage_coe_add_one`, `WithTop.encard_eq_encard_preimage_coe_add_one`
  and their `ncard` versions: sets that contain the adjoined element.
* `WithBot.ncard_Ioo_bot_coe`, `WithTop.ncard_Ioo_coe_top`: intervals with an adjoined endpoint.
* `WithBotTop.ncard_Ioo_bot_top`: the interval between the two adjoined elements.
-/

public section

open Set

variable {α : Type*}

namespace Set

variable [PartialOrder α] {a b : α}

/-- For `a < b`, the interval `Icc a b` has two more elements than `Ioo a b`. -/
theorem encard_Icc_eq_encard_Ioo_add_two (h : a < b) :
    (Icc a b).encard = (Ioo a b).encard + 2 := by
  rw [← insert_right_Ico h.le, ← insert_left_Ioo h, encard_insert_of_notMem (by simp [h.ne']),
    encard_insert_of_notMem (by simp), add_assoc, one_add_one_eq_two]

/-- For `a < b`, the interval `Icc a b` has two more elements than `Ioo a b` if the latter is
finite. -/
theorem ncard_Icc_eq_ncard_Ioo_add_two (h : a < b) (hfin : (Ioo a b).Finite) :
    (Icc a b).ncard = (Ioo a b).ncard + 2 := by
  rw [ncard_def, encard_Icc_eq_encard_Ioo_add_two h, ← hfin.cast_ncard_eq]
  rfl

end Set

namespace WithBot

/-- A subset of `WithBot α` that contains `⊥` has one more element than its part in `α`. -/
theorem encard_eq_encard_preimage_coe_add_one {D : Set (WithBot α)} (hD : ⊥ ∈ D) :
    D.encard = ((↑) ⁻¹' D : Set α).encard + 1 := by
  have h : D = insert ⊥ ((↑) '' ((↑) ⁻¹' D : Set α)) := by
    ext x
    cases x <;> simp [hD]
  conv_lhs => rw [h]
  rw [encard_insert_of_notMem (by simp), WithBot.coe_injective.encard_image]

/-- A subset of `WithBot α` that contains `⊥` has one more element than its part in `α`, if that
part is finite. -/
theorem ncard_eq_ncard_preimage_coe_add_one {D : Set (WithBot α)} (hD : ⊥ ∈ D)
    (hfin : ((↑) ⁻¹' D : Set α).Finite) : D.ncard = ((↑) ⁻¹' D : Set α).ncard + 1 := by
  rw [ncard_def, encard_eq_encard_preimage_coe_add_one hD, ← hfin.cast_ncard_eq]
  rfl

variable [Preorder α]

/-- An open interval between two elements of `α` has the same size in `WithBot α`. -/
@[simp]
theorem ncard_Ioo_coe_coe (a b : α) : (Ioo (a : WithBot α) b).ncard = (Ioo a b).ncard := by
  rw [← image_coe_Ioo, ncard_image_of_injective _ WithBot.coe_injective]

/-- The elements of `WithBot α` strictly between `⊥` and `b` are those of `α` below `b`. -/
@[simp]
theorem ncard_Ioo_bot_coe (b : α) : (Ioo ⊥ (b : WithBot α)).ncard = (Iio b).ncard := by
  rw [← image_coe_Iio, ncard_image_of_injective _ WithBot.coe_injective]

end WithBot

namespace WithTop

/-- A subset of `WithTop α` that contains `⊤` has one more element than its part in `α`. -/
theorem encard_eq_encard_preimage_coe_add_one {D : Set (WithTop α)} (hD : ⊤ ∈ D) :
    D.encard = ((↑) ⁻¹' D : Set α).encard + 1 := by
  have h : D = insert ⊤ ((↑) '' ((↑) ⁻¹' D : Set α)) := by
    ext x
    cases x <;> simp [hD]
  conv_lhs => rw [h]
  rw [encard_insert_of_notMem (by simp), WithTop.coe_injective.encard_image]

/-- A subset of `WithTop α` that contains `⊤` has one more element than its part in `α`, if that
part is finite. -/
theorem ncard_eq_ncard_preimage_coe_add_one {D : Set (WithTop α)} (hD : ⊤ ∈ D)
    (hfin : ((↑) ⁻¹' D : Set α).Finite) : D.ncard = ((↑) ⁻¹' D : Set α).ncard + 1 := by
  rw [ncard_def, encard_eq_encard_preimage_coe_add_one hD, ← hfin.cast_ncard_eq]
  rfl

variable [Preorder α]

/-- An open interval between two elements of `α` has the same size in `WithTop α`. -/
@[simp]
theorem ncard_Ioo_coe_coe (a b : α) : (Ioo (a : WithTop α) b).ncard = (Ioo a b).ncard := by
  rw [← image_coe_Ioo, ncard_image_of_injective _ WithTop.coe_injective]

/-- The elements of `WithTop α` strictly between `a` and `⊤` are those of `α` above `a`. -/
@[simp]
theorem ncard_Ioo_coe_top (a : α) : (Ioo (a : WithTop α) ⊤).ncard = (Ioi a).ncard := by
  rw [← image_coe_Ioi, ncard_image_of_injective _ WithTop.coe_injective]

/-- An element of `α` has as many elements below it in `WithTop α` as in `α`. -/
@[simp]
theorem ncard_Iio_coe (b : α) : (Iio (b : WithTop α)).ncard = (Iio b).ncard := by
  rw [← image_coe_Iio, ncard_image_of_injective _ WithTop.coe_injective]

end WithTop

namespace WithBotTop

/-- The elements strictly between the two adjoined ones are those of `α`. -/
@[simp]
theorem ncard_Ioo_bot_top [Preorder α] : (Ioo (⊥ : WithBotTop α) ⊤).ncard = Nat.card α := by
  rw [← WithBot.coe_top, WithBot.ncard_Ioo_bot_coe, ← WithTop.range_coe, ← image_univ,
    ncard_image_of_injective _ WithTop.coe_injective, ncard_univ]

end WithBotTop
