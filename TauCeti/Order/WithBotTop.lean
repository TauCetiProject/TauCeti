/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Int.ConditionallyCompleteOrder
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

If `α` has an addition or a zero, so does `WithBotTop α`, and the coercion preserves them. For
`α = ℤ` this gives the extended integers `EInt`, where adding an integer is invertible and so
preserves suprema.

## Main results

* `WithBotTop.range_coe`: the range of `WithBotTop.coe : α → WithBotTop α` is `Set.Ioo ⊥ ⊤`.
* `OrderIso.nonempty_orderIso_of_withBotTop`: an order isomorphism
  `WithBotTop α ≃o WithBotTop β` restricts to an order isomorphism `α ≃o β`.
* `WithBotTop.forall_lt_exists_mem_image_coe`: in a nonempty preorder without least or
  greatest element, the image of an order-dense subset is order-dense in `WithBotTop α`.
* `WithBotTop.coe_add`, `WithBotTop.coe_zero`: the coercion to `WithBotTop ι` preserves sums and
  zero.
* `WithBotTop.add_coe_neg_cancel_right`: adding an integer can be undone.
* `WithBotTop.iSup_add_coe`: adding an integer preserves suprema of extended integers.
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

namespace WithBotTop

/-- The coercion `ι → WithBotTop ι` preserves sums. -/
@[simp]
theorem coe_add {ι : Type*} [Add ι] (a b : ι) : ((a + b : ι) : WithBotTop ι) = a + b := (rfl)

/-- The coercion `ι → WithBotTop ι` preserves zero. -/
@[simp]
theorem coe_zero {ι : Type*} [Zero ι] : ((0 : ι) : WithBotTop ι) = 0 := (rfl)

/-- Adding an integer to an extended integer and subtracting it again. -/
theorem add_coe_neg_cancel_right (e : EInt) (n : ℤ) :
    e + (n : EInt) + ((-n : ℤ) : EInt) = e := by
  rw [add_assoc, ← coe_add, add_neg_cancel, coe_zero, add_zero]

/-- Adding an integer preserves suprema of extended integers. -/
theorem iSup_add_coe {ι : Sort*} (e : ι → EInt) (n : ℤ) :
    (⨆ i, e i) + (n : EInt) = ⨆ i, (e i + (n : EInt)) := by
  -- Adding `n` is left adjoint to adding `-n`.
  have h : GaloisConnection (fun a : EInt ↦ a + (n : EInt)) (fun a ↦ a + ((-n : ℤ) : EInt)) := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← add_coe_neg_cancel_right a n]
      exact add_le_add_left h _
    · have hb := add_coe_neg_cancel_right b (-n)
      rw [neg_neg] at hb
      rw [← hb]
      exact add_le_add_left h _
  exact h.l_iSup

end WithBotTop
