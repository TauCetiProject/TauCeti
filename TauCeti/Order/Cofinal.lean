/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cofinal
public import Mathlib.Order.UpperLower.Closure
import Mathlib.SetTheory.Cardinal.Order

/-!
# Cofinal and coinitial sets

Every preorder has a cofinal subset on which `<` is well-founded; in a linear order, such a subset
is well-ordered. The rest of this file is about coinitial sets.

A set `s` in a preorder is coinitial when every element lies above some member of `s`. This file
supplies the order-dual counterparts of Mathlib's `IsCofinal.univ` and `IsCofinal.image`. It also
shows that, for all `p` and `q`, the elements lying below both `p` and `q` or having no common
lower bound with one of them form a coinitial set. In forcing this is a dense set of conditions,
the *pair test* of `p` and `q`.

In forcing, coinitial sets are the dense sets of conditions, and a map of conditions with
coinitial range is a dense map. Along such a map, coinitial sets transfer in both directions: the
image of a coinitial set under a monotone map with coinitial range is coinitial, and the
conditions whose image lies below a member of a coinitial set form a coinitial set when the map
reflects the order and has coinitial range. Composites of monotone maps with coinitial range have
coinitial range. If `s` is coinitial, then for every `q` the elements that lie in `s` and
below `q`, or have no common lower bound with `q`, form a coinitial set: a filter meeting these
sets has, below each of its members, a member lying in `s`. In a product `α × β`, a product of
coinitial sets, and so the preimage of a coinitial set under either projection, is coinitial, and
for a coinitial `D ⊆ α × β` and each `b : β`, the first coordinates of the members of `D` with
second coordinate below `b` form a coinitial set; these are the tests that product forcing puts on
its first factor. Finally, the downward closure of a set `t` is coinitial exactly when every
element has a common lower bound with a member of `t`: in forcing, a set of conditions is predense
exactly when its downward closure is dense.

## Main results

* `TauCeti.exists_isCofinal_wellFoundedLT`: every preorder has a cofinal subset on which `<` is
  well-founded.
* `IsCoinitial.univ`: the whole preorder is coinitial in itself.
* `isCoinitial_setOf_le_and_le_or_not_compatible`: the pair test of `p` and `q` is coinitial.
* `isCoinitial_setOf_le_or_not_compatible`: the test of a single `q` is coinitial.
* `IsCoinitial.image`, `IsCoinitial.range_comp`: images of coinitial sets, and composites of maps
  with coinitial range.
* `IsCoinitial.preimage_lowerClosure`: pulling a coinitial set back along an order-reflecting map
  with coinitial range.
* `IsCoinitial.isCoinitial_setOf_mem_and_le_or_not_compatible`: the localized tests of a
  coinitial set are coinitial.
* `IsCoinitial.prod`, `IsCoinitial.preimage_fst`, `IsCoinitial.preimage_snd`,
  `IsCoinitial.isCoinitial_setOf_exists_le_mk_mem_left`: coinitial sets of a product of orders.
* `TauCeti.isCoinitial_lowerClosure_iff`, `TauCeti.isCoinitialFor_lowerClosure_iff`: coinitiality
  of a downward closure, that is, predensity.
-/

public section

open Set

variable {α β γ : Type*}

section Preorder

variable [Preorder α] [Preorder β] [Preorder γ]

/-- The whole preorder is coinitial in itself. -/
@[simp]
theorem IsCoinitial.univ : IsCoinitial (@univ α) :=
  fun a ↦ ⟨a, ⟨⟩, le_rfl⟩

/-- For all `p` and `q`, the elements `r` that lie below both `p` and `q`, or have no common lower
bound with `p`, or have no common lower bound with `q`, form a coinitial set. In forcing this is the
dense *pair test* of the conditions `p` and `q`. For `p = q` it consists of the elements below `q`
or incompatible with `q` (`isCoinitial_setOf_le_or_not_compatible`). -/
theorem isCoinitial_setOf_le_and_le_or_not_compatible (p q : α) :
    IsCoinitial {r | (r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q} := fun t ↦ by
  by_cases hp : ∃ s, s ≤ t ∧ s ≤ p
  · obtain ⟨s, hst, hsp⟩ := hp
    by_cases hq : ∃ u, u ≤ s ∧ u ≤ q
    · obtain ⟨u, hus, huq⟩ := hq
      exact ⟨u, .inl ⟨hus.trans hsp, huq⟩, hus.trans hst⟩
    · exact ⟨s, .inr (.inr hq), hst⟩
  · exact ⟨t, .inr (.inl hp), le_rfl⟩

/-- For every `q`, the elements that lie below `q` or have no common lower bound with `q` form a
coinitial set. In forcing this is the dense *test* of the condition `q`: the pair test of `q` and
`q` (`isCoinitial_setOf_le_and_le_or_not_compatible`). -/
theorem isCoinitial_setOf_le_or_not_compatible (q : α) :
    IsCoinitial {r | r ≤ q ∨ ¬∃ s, s ≤ r ∧ s ≤ q} := fun t ↦ by
  by_cases h : ∃ s, s ≤ t ∧ s ≤ q
  · obtain ⟨s, hst, hsq⟩ := h
    exact ⟨s, .inl hsq, hst⟩
  · exact ⟨t, .inr h, le_rfl⟩

/-- The image of a coinitial set under a monotone map with coinitial range is coinitial. This is
the order dual of `IsCofinal.image`. -/
theorem IsCoinitial.image {f : α → β} {s : Set α} (hs : IsCoinitial s) (hf : Monotone f)
    (hf' : IsCoinitial (range f)) : IsCoinitial (f '' s) :=
  IsCofinal.image (α := αᵒᵈ) (β := βᵒᵈ) hs hf.dual hf'

/-- The composite of two monotone maps with coinitial range has coinitial range. -/
theorem IsCoinitial.range_comp {ι : Sort*} {f : ι → β} {g : β → γ} (hg : IsCoinitial (range g))
    (hg' : Monotone g) (hf : IsCoinitial (range f)) : IsCoinitial (range (g ∘ f)) := by
  rw [Set.range_comp]
  exact hf.image hg' hg

/-- Along an order-reflecting map `f` with coinitial range, the elements whose image lies below a
member of a coinitial set `s` form a coinitial set. -/
theorem IsCoinitial.preimage_lowerClosure {s : Set β} (hs : IsCoinitial s) {f : α → β}
    (hf : ∀ a a', f a ≤ f a' → a ≤ a') (hf' : IsCoinitial (range f)) :
    IsCoinitial (f ⁻¹' lowerClosure s) := fun a ↦ by
  obtain ⟨b, hb, hba⟩ := hs (f a)
  obtain ⟨_, ⟨c, rfl⟩, hcb⟩ := hf' b
  exact ⟨c, ⟨b, hb, hcb⟩, hf c a (hcb.trans hba)⟩

/-- If `s` is coinitial, then for every `q` the elements that lie in `s` and below `q`, or have no
common lower bound with `q`, form a coinitial set. In forcing, for `s` the range of a dense map,
these sets localize the range below each member of a filter that meets all of them. -/
theorem IsCoinitial.isCoinitial_setOf_mem_and_le_or_not_compatible {s : Set α}
    (hs : IsCoinitial s) (q : α) :
    IsCoinitial {r | (r ∈ s ∧ r ≤ q) ∨ ¬∃ t, t ≤ r ∧ t ≤ q} := fun a ↦ by
  by_cases h : ∃ t, t ≤ a ∧ t ≤ q
  · obtain ⟨t, hta, htq⟩ := h
    obtain ⟨r, hr, hrt⟩ := hs t
    exact ⟨r, .inl ⟨hr, hrt.trans htq⟩, hrt.trans hta⟩
  · exact ⟨a, .inr h, le_rfl⟩

end Preorder

/-! ### Products -/

section Prod

variable [LE α] [LE β]

/-- The product of two coinitial sets is coinitial in the product order. -/
theorem IsCoinitial.prod {s : Set α} {t : Set β} (hs : IsCoinitial s) (ht : IsCoinitial t) :
    IsCoinitial (s ×ˢ t) := fun x ↦
  let ⟨a, ha, hax⟩ := hs x.1
  let ⟨b, hb, hbx⟩ := ht x.2
  ⟨(a, b), ⟨ha, hb⟩, hax, hbx⟩

/-- If `D` is coinitial in `α × β`, then for every `b`, the first coordinates of the members of `D`
whose second coordinate lies below `b` form a coinitial set of `α`. In product forcing these are
the tests on the first factor that make the second-coordinate sections of `D` dense. -/
theorem IsCoinitial.isCoinitial_setOf_exists_le_mk_mem_left {D : Set (α × β)} (hD : IsCoinitial D)
    (b : β) : IsCoinitial {a | ∃ b' ≤ b, (a, b') ∈ D} := fun a ↦
  let ⟨x, hx, hxa, hxb⟩ := hD (a, b)
  ⟨x.1, ⟨x.2, hxb, hx⟩, hxa⟩

/-- If `D` is coinitial in `α × β`, then for every `a`, the second coordinates of the members of
`D` whose first coordinate lies below `a` form a coinitial set of `β`. -/
theorem IsCoinitial.isCoinitial_setOf_exists_le_mk_mem_right {D : Set (α × β)} (hD : IsCoinitial D)
    (a : α) : IsCoinitial {b | ∃ a' ≤ a, (a', b) ∈ D} := fun b ↦
  let ⟨x, hx, hxa, hxb⟩ := hD (a, b)
  ⟨x.2, ⟨x.1, hxa, hx⟩, hxb⟩

end Prod

/-- The elements of `α × β` whose first coordinate lies in a coinitial set `s` form a coinitial
set. -/
theorem IsCoinitial.preimage_fst [LE α] [Preorder β] {s : Set α} (hs : IsCoinitial s) :
    IsCoinitial (Prod.fst ⁻¹' s : Set (α × β)) := by
  rw [← prod_univ]
  exact hs.prod .univ

/-- The elements of `α × β` whose second coordinate lies in a coinitial set `t` form a coinitial
set. -/
theorem IsCoinitial.preimage_snd [Preorder α] [LE β] {t : Set β} (ht : IsCoinitial t) :
    IsCoinitial (Prod.snd ⁻¹' t : Set (α × β)) := by
  rw [← univ_prod]
  exact IsCoinitial.univ.prod ht

namespace TauCeti

variable (α) in
/-- Every preorder has a cofinal subset on which `<` is well-founded: the elements that are not
below any element preceding them in a well-ordering of the type. In particular, every linear order
has a well-ordered cofinal subset. If the order is itself a well-order, `Ordinal.exists_ord_cof_eq`
moreover gives a cofinal subset of the least possible order type. -/
theorem exists_isCofinal_wellFoundedLT [Preorder α] :
    ∃ s : Set α, IsCofinal s ∧ WellFoundedLT s := by
  have hwf : WellFounded (WellOrderingRel (α := α)) := WellOrderingRel.isWellOrder.wf
  refine ⟨{a | ∀ b, WellOrderingRel b a → ¬a < b}, fun a ↦ ?_, ?_⟩
  · -- The first element above `a` in the well-ordering lies in this set.
    obtain ⟨b, hb, hb'⟩ := hwf.has_min (Ici a) nonempty_Ici
    exact ⟨b, fun c hc hbc ↦ hb' c (hb.trans hbc.le) hc, hb⟩
  -- On this set, `<` is contained in the well-ordering.
  refine Subrelation.wf (fun {a b} hab ↦ ?_) (InvImage.wf Subtype.val hwf)
  rcases trichotomous_of WellOrderingRel a.val b.val with h | h | h
  · exact h
  · exact absurd (Subtype.ext h) hab.ne
  · exact absurd hab (a.prop _ h)

variable [Preorder α]

/-- The downward closure of a set `t` is coinitial for the set `s`, every element of `s` lying
above a member of the downward closure, exactly when every element of `s` has a common lower bound
with a member of `t`. In forcing, for `s = Iic p` this says that `t` is *predense below `p`*. -/
theorem isCoinitialFor_lowerClosure_iff {s t : Set α} :
    IsCoinitialFor s (lowerClosure t) ↔ ∀ q ∈ s, ∃ a ∈ t, ∃ r, r ≤ q ∧ r ≤ a := by
  simp only [IsCoinitialFor, SetLike.mem_coe, mem_lowerClosure]
  exact forall₂_congr fun _ _ ↦
    ⟨fun ⟨r, ⟨a, ha, hra⟩, hrq⟩ ↦ ⟨a, ha, r, hrq, hra⟩, fun ⟨a, ha, r, hrq, hra⟩ ↦
      ⟨r, ⟨a, ha, hra⟩, hrq⟩⟩

/-- The downward closure of a set `t` is coinitial exactly when every element has a common lower
bound with a member of `t`. In forcing, `t` is then *predense*: a set of conditions is predense
exactly when its downward closure is dense. -/
theorem isCoinitial_lowerClosure_iff {t : Set α} :
    IsCoinitial (lowerClosure t : Set α) ↔ ∀ q, ∃ a ∈ t, ∃ r, r ≤ q ∧ r ≤ a := by
  simpa only [IsCoinitial, IsCoinitialFor, mem_univ, forall_const] using
    isCoinitialFor_lowerClosure_iff (s := univ) (t := t)

end TauCeti
