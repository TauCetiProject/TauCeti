/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.Hom.Set

/-!
# Evaluating order isomorphisms built as structure instances, and subsingleton sets

`OrderIso.Iic` restricts an order isomorphism `e : α ≃o β` to the interval below a point,
`Set.Iic x ≃o Set.Iic (e x)`. It is built as a structure instance, so an application of it does
not rewrite on its own: a consumer that meets `(e.Iic x) y` in a goal has to unfold the
construction to get anywhere.

The first two lemmas here supply the missing evaluation rules for `OrderIso.Iic`, in both
directions. All the evaluation lemmas of this file hold by `rfl`, and stating them beside the
construction rather than at any use site means no consumer needs the body of a composite order
isomorphism exposed in order to compute with it.

The same holds for `OrderIso.Set.univ : univ ≃o α`, evaluated by `OrderIso.Set.univ_apply`, and for
`StrictMonoOn.orderIso`, the order isomorphism `s ≃o f '' s` induced by a map `f` strictly
monotone on `s`: `StrictMonoOn.orderIso_apply_coe` evaluates it to `f`. These two lemmas evaluate
the forward direction only.

Two subsingleton sets, both empty or both nonempty, are order isomorphic
(`Set.Subsingleton.nonempty_orderIso`).
-/

public section

namespace OrderIso

variable {α β : Type*} [Lattice α] [Lattice β]

/-- **Applying a restricted order isomorphism is applying the original.** -/
@[simp]
theorem Iic_apply_coe (e : α ≃o β) (x : α) (y : Set.Iic x) : ((e.Iic x) y : β) = e y :=
  rfl

/-- **Applying the inverse of a restricted order isomorphism is applying the original
inverse.** -/
@[simp]
theorem Iic_symm_apply_coe (e : α ≃o β) (x : α) (y : Set.Iic (e x)) :
    ((e.Iic x).symm y : α) = e.symm y :=
  rfl

/-- **Applying the order isomorphism `univ ≃o α` is taking the underlying element.** -/
@[simp]
theorem Set.univ_apply {α : Type*} [Preorder α] (x : (_root_.Set.univ : _root_.Set α)) :
    OrderIso.Set.univ x = x :=
  rfl

end OrderIso

/-- **Applying the order isomorphism induced by a strictly monotone map is applying the map.** -/
@[simp]
theorem StrictMonoOn.orderIso_apply_coe {α β : Type*} [LinearOrder α] [Preorder β] (f : α → β)
    (s : Set α) (hf : StrictMonoOn f s) (x : s) : (hf.orderIso f s x : β) = f x :=
  rfl

/-- Two subsingleton sets, both empty or both nonempty, are order isomorphic. -/
theorem Set.Subsingleton.nonempty_orderIso {α β : Type*} [Preorder α] [Preorder β] {s : Set α}
    {t : Set β} (hs : s.Subsingleton) (ht : t.Subsingleton) (h : s.Nonempty ↔ t.Nonempty) :
    Nonempty (s ≃o t) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · obtain rfl := Set.not_nonempty_iff_eq_empty.1 (h.not.1 Set.not_nonempty_empty)
    exact ⟨OrderIso.ofIsEmpty _ _⟩
  · obtain ⟨b, hb⟩ := h.1 ⟨a, ha⟩
    have : Unique s := ⟨⟨⟨a, ha⟩⟩, fun x => Subtype.ext (hs x.property ha)⟩
    have : Unique t := ⟨⟨⟨b, hb⟩⟩, fun x => Subtype.ext (ht x.property hb)⟩
    exact ⟨OrderIso.ofUnique _ _⟩

end
