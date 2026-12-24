/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Order.Interval.Set.WithBotTop
public import Mathlib.Order.WithBotTop

/-!
# Adjoining both endpoints to an order

Adjoining a bottom and a top element to `α` gives `WithBotTop α = WithBot (WithTop α)`, in which
the old elements are exactly those strictly between the adjoined endpoints. Hence an order
isomorphism `WithBotTop α ≃o WithBotTop β`, which fixes the endpoints, carries the old elements
onto the old elements. In a nonempty order without endpoints, an order-dense subset stays
order-dense in `WithBotTop α`.

## Main results

* `WithBotTop.range_coe`: the range of `WithBotTop.coe : α → WithBotTop α` is `Set.Ioo ⊥ ⊤`.
* `OrderIso.nonempty_orderIso_of_withBotTop`: an order isomorphism
  `WithBotTop α ≃o WithBotTop β` restricts to an order isomorphism `α ≃o β`.
* `WithBotTop.forall_lt_exists_mem_image_coe`: in a nonempty preorder without least or
  greatest element, the image of an order-dense subset is order-dense in `WithBotTop α`.
-/

public section

open Set

namespace WithBotTop

/-- The elements of `α` are exactly the elements of `WithBotTop α` strictly between the adjoined
bottom and top elements. -/
theorem range_coe {α : Type*} [Preorder α] :
    range (WithBotTop.coe : α → WithBotTop α) = Ioo ⊥ ⊤ := by
  rw [WithBotTop.coe, range_comp, WithTop.range_coe, WithBot.image_coe_Iio, WithBot.coe_top]

end WithBotTop

namespace OrderIso

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- An order isomorphism between `WithBotTop α` and `WithBotTop β` fixes the adjoined bottom and
top elements, so it restricts to an order isomorphism between `α` and `β`. -/
theorem nonempty_orderIso_of_withBotTop (e : WithBotTop α ≃o WithBotTop β) :
    Nonempty (α ≃o β) := by
  have he : StrictMono (e ∘ WithBotTop.coe : α → WithBotTop β) :=
    e.strictMono.comp WithBotTop.coe_strictMono
  have hrange : range (e ∘ WithBotTop.coe : α → WithBotTop β) = range WithBotTop.coe := by
    rw [range_comp, WithBotTop.range_coe, WithBotTop.range_coe, e.image_Ioo, e.map_bot, e.map_top]
  exact ⟨(he.orderIso _).trans
    ((orderIsoOfEq _ _ hrange).trans (WithBotTop.coe_strictMono.orderIso _).symm)⟩

end OrderIso

namespace WithBotTop

variable {α : Type*} [Preorder α]

/-- In a nonempty preorder without least or greatest element, the image of an order-dense
subset is order-dense in `WithBotTop α`. -/
theorem forall_lt_exists_mem_image_coe [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
    {D : Set α} (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b) (x y : WithBotTop α)
    (hxy : x < y) : ∃ z ∈ WithBotTop.coe '' D, x < z ∧ z < y := by
  -- Find `a < b` in `α` with `x ≤ a` and `b ≤ y`; an element of `D` between them will do.
  obtain ⟨a, b, hab, hxa, hby⟩ : ∃ a b : α, a < b ∧ x ≤ (a : WithBotTop α) ∧
      (b : WithBotTop α) ≤ y := by
    induction x using WithBotTop.rec with
    | bot =>
      induction y using WithBotTop.rec with
      | bot => exact absurd hxy (lt_irrefl _)
      | coe b =>
        obtain ⟨a, ha⟩ := exists_lt b
        exact ⟨a, b, ha, bot_le, le_rfl⟩
      | top =>
        obtain ⟨a, ha⟩ := exists_lt (Classical.arbitrary α)
        exact ⟨a, _, ha, bot_le, le_top⟩
    | coe a =>
      induction y using WithBotTop.rec with
      | bot => exact absurd hxy (not_lt_of_ge bot_le)
      | coe b => exact ⟨a, b, coe_lt_coe.1 hxy, le_rfl, le_rfl⟩
      | top =>
        obtain ⟨b, hb⟩ := exists_gt a
        exact ⟨a, b, hb, le_rfl, le_top⟩
    | top => exact absurd hxy not_top_lt
  obtain ⟨d, hd, had, hdb⟩ := hD a b hab
  exact ⟨_, mem_image_of_mem _ hd, hxa.trans_lt (coe_lt_coe.2 had),
    (coe_lt_coe.2 hdb).trans_le hby⟩

end WithBotTop
