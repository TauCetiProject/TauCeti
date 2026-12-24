/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.Hom.Set
import TauCeti.Data.Set.Function

/-!
# Evaluating order isomorphisms built as structure instances, subsingleton sets, and fixed points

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

For a predicate `p` that holds above an element `x` of `Subtype p`, the elements of `Subtype p`
above `x` are all the elements above `x` in the ambient order (`OrderIso.iciSubtype`).

Two subsingleton sets, both empty or both nonempty, are order isomorphic
(`Set.Subsingleton.nonempty_orderIso`).

An order automorphism fixing every point outside a set `s` fixes the least and the greatest
element of `s` (`OrderIso.apply_eq_self_of_isLeast`, `OrderIso.apply_eq_self_of_isGreatest`);
for instance, an order automorphism that is the identity outside `[a, b]` fixes `a` and `b`.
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

section Subtype

variable {γ : Type*} [Preorder γ] {p : γ → Prop}

/-- If `p` holds for every element above an element `x` of `Subtype p`, then the elements of
`Subtype p` above `x` are all the elements above `x` in the ambient order. -/
def iciSubtype (x : Subtype p) (h : ∀ y, x.val ≤ y → p y) : Set.Ici x ≃o Set.Ici x.val where
  toFun y := ⟨y.val.val, y.property⟩
  invFun y := ⟨⟨y.val, h y.val y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem iciSubtype_apply_coe (x : Subtype p) (h : ∀ y, x.val ≤ y → p y) (y : Set.Ici x) :
    (iciSubtype x h y : γ) = y.val.val :=
  (rfl)

@[simp]
theorem iciSubtype_symm_apply_coe (x : Subtype p) (h : ∀ y, x.val ≤ y → p y)
    (y : Set.Ici x.val) : (((iciSubtype x h).symm y : Subtype p) : γ) = y :=
  (rfl)

end Subtype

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

namespace OrderIso

variable {α : Type*} [PartialOrder α] {f : α ≃o α} {s : Set α} {a : α}

/-- An order automorphism fixing every point outside `s` fixes the least element of `s`. -/
theorem apply_eq_self_of_isLeast (h : ∀ x ∉ s, f x = x) (ha : IsLeast s a) : f a = a := by
  have h' : ∀ x ∉ s, f.symm x = x := fun x hx ↦ f.symm_apply_eq.2 (h x hx).symm
  refine le_antisymm ?_ (ha.2 (f.injective.mapsTo_of_eq_self h ha.1))
  simpa using f.monotone (ha.2 (f.symm.injective.mapsTo_of_eq_self h' ha.1))

/-- An order automorphism fixing every point outside `s` fixes the greatest element of `s`. -/
theorem apply_eq_self_of_isGreatest (h : ∀ x ∉ s, f x = x) (ha : IsGreatest s a) : f a = a := by
  have h' : ∀ x ∉ s, f.symm x = x := fun x hx ↦ f.symm_apply_eq.2 (h x hx).symm
  refine le_antisymm (ha.2 (f.injective.mapsTo_of_eq_self h ha.1)) ?_
  simpa using f.monotone (ha.2 (f.symm.injective.mapsTo_of_eq_self h' ha.1))

end OrderIso

end
