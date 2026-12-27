/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import Mathlib.Order.LatticeIntervals
public import TauCeti.Order.Hom.Set

import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# The proper part of a bounded order

The proper part of a bounded partially ordered set `α` is `α` without its least and greatest
elements. Its order complex is the topological object attached to `α`: the whole of `α` has a
greatest element, so its order complex is a cone. For the subspaces of a vector space the proper
part is the poset of nonzero proper subspaces, whose order complex is the Tits building.

## Main declarations

* `TauCeti.ProperPart α`: the elements of `α` other than `⊥` and `⊤`.
* `OrderIso.properPart`: an order isomorphism restricts to the proper parts.
* `TauCeti.ProperPart.iicEquiv`: the proper part of the interval `[⊥, x]` is the set of elements of
  the proper part of `α` below `x`.
* `TauCeti.ProperPart.nonempty_iff`: the proper part is nonempty exactly when the Krull dimension
  exceeds one.
* `TauCeti.ProperPart.krullDim_add_two_le`: the Krull dimension of the proper part is smaller by at
  least two.
* `TauCeti.ProperPart.not_strictMono_of_krullDim_le`: if the Krull dimension is at most `n + 1`,
  then `n + 1` elements of the proper part do not form a strictly increasing chain.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, Section 3.8.
-/

public section

namespace TauCeti

/-- The proper part of a bounded order: its elements other than `⊥` and `⊤`. -/
abbrev ProperPart (α : Type*) [LE α] [BoundedOrder α] : Type _ :=
  {x : α // x ≠ ⊥ ∧ x ≠ ⊤}

end TauCeti

namespace OrderIso

variable {α β γ : Type*} [PartialOrder α] [BoundedOrder α] [PartialOrder β] [BoundedOrder β]
  [PartialOrder γ] [BoundedOrder γ]

/-- An isomorphism of bounded orders restricts to an isomorphism of their proper parts. -/
def properPart (e : α ≃o β) : TauCeti.ProperPart α ≃o TauCeti.ProperPart β :=
  e.subtypeEquiv fun x ↦ by simp

@[simp]
lemma coe_properPart_apply (e : α ≃o β) (x : TauCeti.ProperPart α) :
    (e.properPart x : β) = e x :=
  e.subtypeEquiv_apply_coe _ x

@[simp]
lemma properPart_symm (e : α ≃o β) : e.properPart.symm = e.symm.properPart := by
  ext; simp [properPart]

@[simp]
lemma properPart_refl : (OrderIso.refl α).properPart = .refl _ := by
  ext; simp

@[simp]
lemma properPart_trans (e : α ≃o β) (e' : β ≃o γ) :
    (e.trans e').properPart = e.properPart.trans e'.properPart := by
  ext; simp

end OrderIso

namespace TauCeti.ProperPart

variable {α : Type*} [PartialOrder α] [BoundedOrder α]

/-- The proper part of the interval `[⊥, x]` below an element `x` of the proper part of `α` consists
of the elements of the proper part of `α` that are less than `x`. -/
def iicEquiv (x : ProperPart α) : ProperPart (Set.Iic x.val) ≃o Set.Iio x where
  toFun y :=
    have hy : y.val.val < x.val := lt_of_le_of_ne y.val.property fun h ↦
      y.property.2 (Subtype.ext h)
    ⟨⟨y.val, fun h ↦ y.property.1 (Subtype.ext h), (hy.trans_le le_top).ne⟩, hy⟩
  invFun y := ⟨⟨y.val, y.property.le⟩, fun h ↦ y.val.property.1 (congrArg Subtype.val h),
    fun h ↦ y.property.ne (congrArg (fun z : Set.Iic x.val ↦ z.val) h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
lemma coe_iicEquiv_apply (x : ProperPart α) (y : ProperPart (Set.Iic x.val)) :
    ((x.iicEquiv y).val : α) = y.val := (rfl)

@[simp]
lemma coe_iicEquiv_symm_apply (x : ProperPart α) (y : Set.Iio x) :
    ((x.iicEquiv.symm y).val : α) = y.val := (rfl)

/-- The proper part is empty exactly when the Krull dimension is at most one. -/
lemma isEmpty_iff : IsEmpty (ProperPart α) ↔ Order.krullDim α ≤ 1 := by
  simp only [Order.krullDim_le_one_iff_of_boundedOrder, isEmpty_subtype, not_and_or, not_not]

/-- The proper part is nonempty exactly when the Krull dimension is greater than one. -/
lemma nonempty_iff : Nonempty (ProperPart α) ↔ 1 < Order.krullDim α := by
  rw [← not_isEmpty_iff, isEmpty_iff, not_le]

/-- The Krull dimension of the proper part is smaller than that of the whole order by at least
two. -/
lemma krullDim_add_two_le : Order.krullDim (ProperPart α) + 2 ≤ Order.krullDim α := by
  obtain h | h := isEmpty_or_nonempty (ProperPart α)
  · rw [Order.krullDim_eq_bot, WithBot.bot_add]
    exact bot_le
  · -- A chain of the proper part can be extended by `⊥` and `⊤`.
    rw [← one_add_one_eq_two, ← add_assoc, ← Order.krullDim_withTop, ← Order.krullDim_withBot]
    obtain ⟨z⟩ := h
    have h₀ : (⊥ : α) < ⊤ := (bot_lt_iff_ne_bot.2 z.property.1).trans_le le_top
    refine Order.krullDim_le_of_strictMono
      (WithBot.recBotCoe ⊥ (WithTop.recTopCoe ⊤ Subtype.val)) ?_
    exact WithBot.strictMono_iff.2 ⟨WithTop.strictMono_iff.2
      ⟨Subtype.val_strictMono _, fun x ↦ lt_top_iff_ne_top.2 x.property.2⟩,
      WithTop.forall.2 ⟨h₀, fun x ↦ bot_lt_iff_ne_bot.2 x.property.1⟩⟩

/-- In a bounded order of Krull dimension at most `n + 1`, there is no strictly increasing chain of
`n + 1` elements other than `⊥` and `⊤`. -/
lemma not_strictMono_of_krullDim_le {n : ℕ} (h : Order.krullDim α ≤ (n + 1 : ℕ))
    (s : Fin (n + 1) → ProperPart α) : ¬ StrictMono s := fun hs ↦ by
  have h' := (add_le_add_left (Order.LTSeries.length_le_krullDim (LTSeries.mk n s hs)) 2).trans
    (krullDim_add_two_le.trans h)
  rw [LTSeries.mk_length, ← Nat.cast_ofNat (n := 2), ← Nat.cast_add, Nat.cast_le] at h'
  lia

end TauCeti.ProperPart
