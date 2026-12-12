/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cofinal
public import Mathlib.Order.UpperLower.Closure

/-!
# Coinitial sets

A set `s` in a preorder is coinitial when every element lies above some member of `s`. This file
supplies the order-dual counterpart of Mathlib's `IsCofinal.univ`. It also shows that, for all
`p` and `q`, the elements lying below both `p` and `q` or having no common lower bound with one of
them form a coinitial set. In forcing this is a dense set of conditions, the *pair test* of `p`
and `q`. Finally, the downward closure of a set `t` is coinitial exactly when every element has a
common lower bound with a member of `t`: in forcing, a set of conditions is predense exactly when
its downward closure is dense.

## Main results

* `IsCoinitial.univ`: the whole preorder is coinitial in itself.
* `isCoinitial_setOf_le_and_le_or_not_compatible`: the pair test of `p` and `q` is coinitial.
* `TauCeti.isCoinitial_lowerClosure_iff`, `TauCeti.isCoinitialFor_lowerClosure_iff`: coinitiality
  of a downward closure, that is, predensity.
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

namespace TauCeti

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
