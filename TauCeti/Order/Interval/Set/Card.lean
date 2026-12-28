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
* `Function.Injective.encard_eq_encard_preimage_add_one` and its `ncard` version: sets that contain
  the only point outside the range of an injective map.
* `WithBot.range_coe_eq_compl`, `WithTop.range_coe_eq_compl`: `α` is everything except the adjoined
  element.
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
  exact_mod_cast ENat.toNat_natCast (_ + 2)

end Set

namespace Function.Injective

variable {β : Type*} {f : α → β} {t : β} {D : Set β}

/-- If the range of an injective map `f` omits only the point `t`, then a set that contains `t` has
one more element than its preimage under `f`. -/
theorem encard_eq_encard_preimage_add_one (hf : f.Injective) (hrange : range f = {t}ᶜ)
    (ht : t ∈ D) : D.encard = (f ⁻¹' D).encard + 1 := by
  rw [← hf.encard_image, image_preimage_eq_inter_range, hrange, ← sdiff_eq,
    encard_sdiff_singleton_add_one ht]

/-- If the range of an injective map `f` omits only the point `t`, then a set that contains `t` has
one more element than its preimage under `f`, if that preimage is finite. -/
theorem ncard_eq_ncard_preimage_add_one (hf : f.Injective) (hrange : range f = {t}ᶜ)
    (ht : t ∈ D) (hfin : (f ⁻¹' D).Finite) : D.ncard = (f ⁻¹' D).ncard + 1 := by
  rw [ncard_def, hf.encard_eq_encard_preimage_add_one hrange ht, ← hfin.cast_ncard_eq]
  exact_mod_cast ENat.toNat_natCast (_ + 1)

end Function.Injective

namespace WithBot

/-- The elements of `α` are the elements of `WithBot α` other than `⊥`. -/
theorem range_coe_eq_compl (α : Type*) : range ((↑) : α → WithBot α) = {⊥}ᶜ := by
  ext x
  cases x <;> simp

/-- A subset of `WithBot α` that contains `⊥` has one more element than its part in `α`. -/
theorem encard_eq_encard_preimage_coe_add_one {D : Set (WithBot α)} (hD : ⊥ ∈ D) :
    D.encard = ((↑) ⁻¹' D : Set α).encard + 1 :=
  WithBot.coe_injective.encard_eq_encard_preimage_add_one (range_coe_eq_compl α) hD

/-- A subset of `WithBot α` that contains `⊥` has one more element than its part in `α`, if that
part is finite. -/
theorem ncard_eq_ncard_preimage_coe_add_one {D : Set (WithBot α)} (hD : ⊥ ∈ D)
    (hfin : ((↑) ⁻¹' D : Set α).Finite) : D.ncard = ((↑) ⁻¹' D : Set α).ncard + 1 :=
  WithBot.coe_injective.ncard_eq_ncard_preimage_add_one (range_coe_eq_compl α) hD hfin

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

/-- The elements of `α` are the elements of `WithTop α` other than `⊤`. -/
theorem range_coe_eq_compl (α : Type*) : range ((↑) : α → WithTop α) = {⊤}ᶜ := by
  ext x
  cases x <;> simp

/-- A subset of `WithTop α` that contains `⊤` has one more element than its part in `α`. -/
theorem encard_eq_encard_preimage_coe_add_one {D : Set (WithTop α)} (hD : ⊤ ∈ D) :
    D.encard = ((↑) ⁻¹' D : Set α).encard + 1 :=
  WithTop.coe_injective.encard_eq_encard_preimage_add_one (range_coe_eq_compl α) hD

/-- A subset of `WithTop α` that contains `⊤` has one more element than its part in `α`, if that
part is finite. -/
theorem ncard_eq_ncard_preimage_coe_add_one {D : Set (WithTop α)} (hD : ⊤ ∈ D)
    (hfin : ((↑) ⁻¹' D : Set α).Finite) : D.ncard = ((↑) ⁻¹' D : Set α).ncard + 1 :=
  WithTop.coe_injective.ncard_eq_ncard_preimage_add_one (range_coe_eq_compl α) hD hfin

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
