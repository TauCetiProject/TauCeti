/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cofinal

/-!
# Coinitial sets

A set `s` in a preorder is coinitial when every element lies above some member of `s`. This file
supplies the order-dual counterpart of Mathlib's `IsCofinal.univ`. It also shows that, for all
`p` and `q`, the elements lying below both `p` and `q` or having no common lower bound with one of
them form a coinitial set. In forcing this is a dense set of conditions, the *pair test* of `p`
and `q`.

## Main results

* `IsCoinitial.univ`: the whole preorder is coinitial in itself.
* `isCoinitial_setOf_le_and_le_or_not_compatible`: the pair test of `p` and `q` is coinitial.
-/

public section

open Set

variable {α : Type*} [Preorder α]

/-- The whole preorder is coinitial in itself. -/
@[simp]
theorem IsCoinitial.univ : IsCoinitial (@univ α) :=
  fun a ↦ ⟨a, ⟨⟩, le_rfl⟩

/-- For all `p` and `q`, the elements `r` that lie below both `p` and `q`, or have no common lower
bound with `p`, or have no common lower bound with `q`, form a coinitial set. In forcing this is the
dense *pair test* of the conditions `p` and `q`. For `p = q` it consists of the elements below `q`
or incompatible with `q`. -/
theorem isCoinitial_setOf_le_and_le_or_not_compatible (p q : α) :
    IsCoinitial {r | (r ≤ p ∧ r ≤ q) ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ q} := fun t ↦ by
  by_cases hp : ∃ s, s ≤ t ∧ s ≤ p
  · obtain ⟨s, hst, hsp⟩ := hp
    by_cases hq : ∃ u, u ≤ s ∧ u ≤ q
    · obtain ⟨u, hus, huq⟩ := hq
      exact ⟨u, .inl ⟨hus.trans hsp, huq⟩, hus.trans hst⟩
    · exact ⟨s, .inr (.inr hq), hst⟩
  · exact ⟨t, .inr (.inl hp), le_rfl⟩
