/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Order.Interval.Set.WithBotTop
public import TauCeti.Order.CompleteLattice.OfIsLUB
public import TauCeti.Order.Completion

/-!
# Cantor's isomorphism theorem for complete linear orders

A subset `D` of a linear order is *order-dense* when every interval `(a, b)` with `a < b` contains
an element of `D`. Cantor showed that the linear continuum is determined, as an ordered set, by
completeness and a countable order-dense subset: two nontrivial linear orders in which every set
has a least upper bound, each with a countable order-dense subset, are order isomorphic. Without
endpoints, and with least upper bounds only for nonempty sets that are bounded above, the same
holds. These are the order-theoretic characterisations of the unit interval and of the real line,
which are stated for `Set.Icc (0 : ℝ) 1` and `ℝ` in
`TauCeti.Topology.Instances.Real.Characterization`.

The proof for complete linear orders removes the least and the greatest element from the two
order-dense subsets. What remains is still order-dense, and as a linear order it is countable,
nonempty, densely ordered and without endpoints, so Cantor's back-and-forth theorem
`Order.iso_of_countable_dense` makes the two remainders order isomorphic. An order isomorphism
between order-dense subsets of complete linear orders extends to the orders
(`TauCeti.existsUnique_orderIso_extending`). For orders without endpoints, a least and a greatest
element are adjoined: `WithBot (WithTop α)` has all least upper bounds, the image of an
order-dense subset is order-dense in it, and an order isomorphism of the extended orders carries
the old elements onto the old elements (`OrderIso.nonempty_orderIso_of_withBot_withTop`).

## Main results

* `TauCeti.nonempty_orderIso_of_countable_of_forall_lt`: two nontrivial complete linear orders
  with countable order-dense subsets are order isomorphic.
* `TauCeti.nonempty_orderIso_of_isLUB_of_countable`: the same for nontrivial linear orders in
  which every set has a least upper bound.
* `TauCeti.nonempty_orderIso_of_isLUB_of_bddAbove_of_countable`: two nonempty linear orders
  without least or greatest element, in which every nonempty set that is bounded above has a least
  upper bound, with countable order-dense subsets, are order isomorphic.
* `OrderIso.nonempty_orderIso_of_withBot_withTop`: an order isomorphism
  `WithBot (WithTop α) ≃o WithBot (WithTop β)` restricts to an order isomorphism `α ≃o β`.

## References

* G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Math. Ann. 46 (1895),
  481–512, §9 (the order type of the rationals) and §11 (the order type of the linear continuum).
* J. G. Hocking, G. S. Young, *Topology*, Addison-Wesley, 1961, Chapter 2.
-/

public section

open Set

/-- The elements of `α` are exactly the elements of `WithBot (WithTop α)` strictly between the
adjoined bottom and top elements. -/
private theorem WithBot.range_coe_coe {α : Type*} [Preorder α] :
    range (fun a : α ↦ ((a : WithTop α) : WithBot (WithTop α))) = Ioo ⊥ ⊤ := by
  rw [show (fun a : α ↦ ((a : WithTop α) : WithBot (WithTop α))) =
    ((↑) : WithTop α → WithBot (WithTop α)) ∘ ((↑) : α → WithTop α) from rfl, range_comp,
    WithTop.range_coe, WithBot.image_coe_Iio, WithBot.coe_top]

namespace OrderIso

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- An order isomorphism between `WithBot (WithTop α)` and `WithBot (WithTop β)` fixes the adjoined
bottom and top elements, so it restricts to an order isomorphism between `α` and `β`. -/
theorem nonempty_orderIso_of_withBot_withTop (e : WithBot (WithTop α) ≃o WithBot (WithTop β)) :
    Nonempty (α ≃o β) := by
  have hα : StrictMono (fun a : α ↦ ((a : WithTop α) : WithBot (WithTop α))) :=
    WithBot.coe_strictMono.comp WithTop.coe_strictMono
  have hβ : StrictMono (fun b : β ↦ ((b : WithTop β) : WithBot (WithTop β))) :=
    WithBot.coe_strictMono.comp WithTop.coe_strictMono
  have he : StrictMono (fun a : α ↦ e ((a : WithTop α) : WithBot (WithTop α))) :=
    e.strictMono.comp hα
  have hrange : range (fun a : α ↦ e ((a : WithTop α) : WithBot (WithTop α))) =
      range (fun b : β ↦ ((b : WithTop β) : WithBot (WithTop β))) := by
    rw [WithBot.range_coe_coe, range_comp' (⇑e), WithBot.range_coe_coe, e.image_Ioo, e.map_bot,
      e.map_top]
  exact ⟨(he.orderIso _).trans ((orderIsoOfEq _ _ hrange).trans (hβ.orderIso _).symm)⟩

end OrderIso

namespace TauCeti

variable {α β : Type*}

section CompleteLinearOrder

variable [CompleteLinearOrder α]

/-- An order-dense subset of a complete linear order stays order-dense when the least and the
greatest element are removed from it. -/
private theorem forall_lt_exists_mem_inter_Ioo {D : Set α}
    (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    ∀ a b, a < b → ∃ d ∈ D ∩ Ioo ⊥ ⊤, a < d ∧ d < b := fun a b hab ↦
  let ⟨d, hd, had, hdb⟩ := hD a b hab
  ⟨d, ⟨hd, bot_le.trans_lt had, hdb.trans_le le_top⟩, had, hdb⟩

/-- A countable order-dense subset of a nontrivial complete linear order, with the least and the
greatest element removed, is a countable, nonempty, densely ordered linear order without least or
greatest element: the hypotheses of Cantor's back-and-forth theorem. -/
private theorem cantor_hypotheses_inter_Ioo [Nontrivial α] {D : Set α} (hDc : D.Countable)
    (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    Countable ↥(D ∩ Ioo ⊥ ⊤) ∧ DenselyOrdered ↥(D ∩ Ioo ⊥ ⊤) ∧ NoMinOrder ↥(D ∩ Ioo ⊥ ⊤) ∧
      NoMaxOrder ↥(D ∩ Ioo ⊥ ⊤) ∧ Nonempty ↥(D ∩ Ioo ⊥ ⊤) := by
  have hD' := forall_lt_exists_mem_inter_Ioo hD
  refine ⟨(hDc.mono inter_subset_left).to_subtype, ⟨fun a b hab ↦ ?_⟩, ⟨fun a ↦ ?_⟩,
    ⟨fun a ↦ ?_⟩, ?_⟩
  · obtain ⟨d, hd, had, hdb⟩ := hD' a b hab
    exact ⟨⟨d, hd⟩, had, hdb⟩
  · obtain ⟨d, hd, -, hda⟩ := hD' ⊥ a a.property.2.1
    exact ⟨⟨d, hd⟩, hda⟩
  · obtain ⟨d, hd, had, -⟩ := hD' a ⊤ a.property.2.2
    exact ⟨⟨d, hd⟩, had⟩
  · obtain ⟨d, hd, -⟩ := hD' ⊥ ⊤ bot_lt_top
    exact ⟨⟨d, hd⟩⟩

variable [CompleteLinearOrder β]

/-- **Cantor's isomorphism theorem for complete linear orders.** Two nontrivial complete linear
orders, each with a countable order-dense subset, are order isomorphic. -/
theorem nonempty_orderIso_of_countable_of_forall_lt [Nontrivial α] [Nontrivial β] {D : Set α}
    {E : Set β} (hDc : D.Countable) (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b)
    (hEc : E.Countable) (hE : ∀ a b, a < b → ∃ e ∈ E, a < e ∧ e < b) :
    Nonempty (α ≃o β) := by
  obtain ⟨_, _, _, _, _⟩ := cantor_hypotheses_inter_Ioo hDc hD
  obtain ⟨_, _, _, _, _⟩ := cantor_hypotheses_inter_Ioo hEc hE
  obtain ⟨ι⟩ := Order.iso_of_countable_dense ↥(D ∩ Ioo ⊥ ⊤) ↥(E ∩ Ioo ⊥ ⊤)
  exact ⟨(existsUnique_orderIso_extending (forall_lt_exists_mem_inter_Ioo hD)
    (forall_lt_exists_mem_inter_Ioo hE) ι).exists.choose⟩

end CompleteLinearOrder

section LinearOrder

variable [LinearOrder α] [LinearOrder β]

/-- **Cantor's isomorphism theorem for linear orders with all least upper bounds.** Two
nontrivial linear orders in which every set has a least upper bound, each with a countable
order-dense subset, are order isomorphic. -/
theorem nonempty_orderIso_of_isLUB_of_countable [Nontrivial α] [Nontrivial β]
    (hα : ∀ s : Set α, ∃ a, IsLUB s a) (hβ : ∀ s : Set β, ∃ b, IsLUB s b) {D : Set α}
    {E : Set β} (hDc : D.Countable) (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b)
    (hEc : E.Countable) (hE : ∀ a b, a < b → ∃ e ∈ E, a < e ∧ e < b) :
    Nonempty (α ≃o β) :=
  letI := completeLinearOrderOfIsLUB α hα
  letI := completeLinearOrderOfIsLUB β hβ
  nonempty_orderIso_of_countable_of_forall_lt hDc hD hEc hE

/-- In a linear order without least or greatest element, the image of an order-dense subset is
order-dense in `WithBot (WithTop α)`. -/
private theorem forall_lt_exists_mem_image_coe_coe [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
    {D : Set α} (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b) (x y : WithBot (WithTop α))
    (hxy : x < y) :
    ∃ z ∈ (fun a : α ↦ ((a : WithTop α) : WithBot (WithTop α))) '' D, x < z ∧ z < y := by
  -- Find `a < b` in `α` with `x ≤ a` and `b ≤ y`; an element of `D` between them will do.
  obtain ⟨a, b, hab, hxa, hby⟩ : ∃ a b : α, a < b ∧ x ≤ ((a : WithTop α) : WithBot (WithTop α)) ∧
      ((b : WithTop α) : WithBot (WithTop α)) ≤ y := by
    induction x with
    | bot =>
      induction y with
      | bot => exact absurd hxy (lt_irrefl _)
      | coe y =>
        induction y with
        | top =>
          obtain ⟨a, ha⟩ := exists_lt (Classical.arbitrary α)
          exact ⟨a, _, ha, bot_le, WithBot.coe_le_coe.2 le_top⟩
        | coe b =>
          obtain ⟨a, ha⟩ := exists_lt b
          exact ⟨a, b, ha, bot_le, le_rfl⟩
    | coe x =>
      induction x with
      | top => exact absurd hxy (not_lt_of_ge (WithBot.coe_le_coe.2 le_top |>.trans' le_top))
      | coe a =>
        induction y with
        | bot => exact absurd hxy (not_lt_of_ge bot_le)
        | coe y =>
          induction y with
          | top =>
            obtain ⟨b, hb⟩ := exists_gt a
            exact ⟨a, b, hb, le_rfl, WithBot.coe_le_coe.2 le_top⟩
          | coe b => exact ⟨a, b, by simpa using hxy, le_rfl, le_rfl⟩
  obtain ⟨d, hd, had, hdb⟩ := hD a b hab
  exact ⟨_, mem_image_of_mem _ hd, hxa.trans_lt (by simpa using had),
    (by simpa using hdb : ((d : WithTop α) : WithBot (WithTop α)) < _).trans_le hby⟩

/-- **Cantor's isomorphism theorem for conditionally complete linear orders.** Two nonempty linear
orders without least or greatest element, in which every nonempty set that is bounded above has a
least upper bound, each with a countable order-dense subset, are order isomorphic. -/
theorem nonempty_orderIso_of_isLUB_of_bddAbove_of_countable [Nonempty α] [NoMinOrder α]
    [NoMaxOrder α] [Nonempty β] [NoMinOrder β] [NoMaxOrder β]
    (hα : ∀ s : Set α, s.Nonempty → BddAbove s → ∃ a, IsLUB s a)
    (hβ : ∀ s : Set β, s.Nonempty → BddAbove s → ∃ b, IsLUB s b) {D : Set α} {E : Set β}
    (hDc : D.Countable) (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b)
    (hEc : E.Countable) (hE : ∀ a b, a < b → ∃ e ∈ E, a < e ∧ e < b) :
    Nonempty (α ≃o β) := by
  obtain ⟨F⟩ := nonempty_orderIso_of_isLUB_of_countable (WithBot.WithTop.exists_isLUB hα)
    (WithBot.WithTop.exists_isLUB hβ) (hDc.image _) (forall_lt_exists_mem_image_coe_coe hD)
    (hEc.image _) (forall_lt_exists_mem_image_coe_coe hE)
  exact F.nonempty_orderIso_of_withBot_withTop

end LinearOrder

end TauCeti
