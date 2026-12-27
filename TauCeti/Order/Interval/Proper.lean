/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.UpperLower.CompleteLattice
public import TauCeti.Order.Interval.Basic
public import TauCeti.Order.ProperPart

/-!
# The proper closed intervals of a bounded order

The nonempty closed intervals `[a, b]` of a bounded partially ordered set `α`, ordered by inclusion,
have the greatest element `[⊥, ⊤]`. The remaining ones are the *proper* intervals. So `[a, b]` is
below `[a', b']` when `a' ≤ a ≤ b ≤ b'`.

The intervals with `a ≠ ⊥` and those with `b ≠ ⊤` are two lower sets which cover the proper
intervals. Their intersection consists of the intervals of the proper part of `α`, and no element
of the complement of one is comparable with an element of the complement of the other. If `α` is
simple, that is `⊥ ≠ ⊤` and there is no other element, then `[⊥, ⊥]` and `[⊤, ⊤]` are the only
proper intervals.

For the lattice of subspaces of a vector space `V` the proper intervals are the layers
`W₀ ≤ W₁ ≤ V` other than `(0, V)`.

## Main declarations

* `TauCeti.ProperInterval α`: the nonempty closed intervals of `α` other than `[⊥, ⊤]`.
* `OrderIso.properInterval`: the functoriality of the proper intervals for order isomorphisms.
* `TauCeti.ProperInterval.lowerPart`, `TauCeti.ProperInterval.upperPart`: the lower sets of the
  intervals `[a, b]` with `a ≠ ⊥`, and with `b ≠ ⊤`.
* `TauCeti.ProperInterval.lowerPart_sup_upperPart`: they cover the proper intervals.
* `TauCeti.ProperInterval.infEquiv`: their intersection is the poset of intervals of the proper
  part of `α`.
* `TauCeti.ProperInterval.toLowerPart`, `TauCeti.ProperInterval.toUpperPart`: the inclusions of the
  intersection in the two lower sets.
* `TauCeti.ProperInterval.equivBool`: a simple order has exactly two proper intervals.

## References

* D. Quillen, *Finite generation of the groups Kᵢ of rings of algebraic integers*, Lecture Notes in
  Math. 341 (1973), 179–198, Section 1.
-/

public section

namespace TauCeti

/-- The proper intervals of a bounded order: its nonempty closed intervals other than `[⊥, ⊤]`,
ordered by inclusion. -/
abbrev ProperInterval (α : Type*) [PartialOrder α] [BoundedOrder α] : Type _ :=
  {I : NonemptyInterval α // I ≠ ⊤}

namespace ProperInterval

variable {α : Type*} [PartialOrder α] [BoundedOrder α] {I J : ProperInterval α}

lemma le_iff : I ≤ J ↔ J.val.fst ≤ I.val.fst ∧ I.val.snd ≤ J.val.snd := .rfl

variable (α) in
/-- The lower set of the proper intervals `[a, b]` with `a ≠ ⊥`. -/
def lowerPart : LowerSet (ProperInterval α) where
  carrier := {I | I.val.fst ≠ ⊥}
  lower' _ _ h hI := ne_bot_of_le_ne_bot hI (le_iff.1 h).1

variable (α) in
/-- The lower set of the proper intervals `[a, b]` with `b ≠ ⊤`. -/
def upperPart : LowerSet (ProperInterval α) where
  carrier := {I | I.val.snd ≠ ⊤}
  lower' _ _ h hI := ne_top_of_le_ne_top hI (le_iff.1 h).2

@[simp]
lemma mem_lowerPart : I ∈ lowerPart α ↔ I.val.fst ≠ ⊥ := .rfl

@[simp]
lemma mem_upperPart : I ∈ upperPart α ↔ I.val.snd ≠ ⊤ := .rfl

variable (α) in
/-- The proper intervals with `a ≠ ⊥` and those with `b ≠ ⊤` cover the proper intervals. -/
@[simp]
lemma lowerPart_sup_upperPart : lowerPart α ⊔ upperPart α = ⊤ :=
  SetLike.ext fun I ↦ by simpa using NonemptyInterval.ne_top_iff.1 I.property

/-- No interval outside `lowerPart` is below one outside `upperPart`. -/
lemma not_le_of_notMem_lowerPart (hI : I ∉ lowerPart α) (hJ : J ∉ upperPart α) : ¬ I ≤ J :=
  fun h ↦ (NonemptyInterval.ne_top_iff.1 J.property).elim
    (fun hJ' ↦ hJ' (le_bot_iff.1 ((le_iff.1 h).1.trans_eq (by simpa using hI)))) (by simpa using hJ)

/-- No interval outside `upperPart` is below one outside `lowerPart`. -/
lemma not_le_of_notMem_upperPart (hI : I ∉ upperPart α) (hJ : J ∉ lowerPart α) : ¬ I ≤ J :=
  fun h ↦ (NonemptyInterval.ne_top_iff.1 J.property).elim (by simpa using hJ)
    fun hJ' ↦ hJ' (top_le_iff.1 ((show I.val.snd = ⊤ by simpa using hI).symm.trans_le
      (le_iff.1 h).2))

variable (α) in
/-- The proper intervals `[a, b]` with `a ≠ ⊥` and `b ≠ ⊤` are the intervals of the proper part. -/
def infEquiv : ↥(lowerPart α ⊓ upperPart α) ≃o NonemptyInterval (ProperPart α) where
  toFun I := ⟨⟨⟨I.val.val.fst, I.property.1, ne_top_of_le_ne_top I.property.2 I.val.val.fst_le_snd⟩,
    ⟨I.val.val.snd, ne_bot_of_le_ne_bot I.property.1 I.val.val.fst_le_snd, I.property.2⟩⟩,
    I.val.val.fst_le_snd⟩
  invFun I := ⟨⟨⟨⟨I.fst, I.snd⟩, I.fst_le_snd⟩,
    NonemptyInterval.ne_top_iff.2 (.inl I.fst.property.1)⟩, I.fst.property.1, I.snd.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

@[simp]
lemma coe_fst_infEquiv_apply (I : ↥(lowerPart α ⊓ upperPart α)) :
    ((infEquiv α I).fst : α) = I.val.val.fst := (rfl)

@[simp]
lemma coe_snd_infEquiv_apply (I : ↥(lowerPart α ⊓ upperPart α)) :
    ((infEquiv α I).snd : α) = I.val.val.snd := (rfl)

@[simp]
lemma fst_infEquiv_symm_apply (I : NonemptyInterval (ProperPart α)) :
    ((infEquiv α).symm I).val.val.fst = I.fst := (rfl)

@[simp]
lemma snd_infEquiv_symm_apply (I : NonemptyInterval (ProperPart α)) :
    ((infEquiv α).symm I).val.val.snd = I.snd := (rfl)

variable (α) in
/-- The intervals of the proper part, as proper intervals `[a, b]` with `a ≠ ⊥`. -/
def toLowerPart : NonemptyInterval (ProperPart α) ↪o lowerPart α :=
  (infEquiv α).symm.toOrderEmbedding.trans (Subtype.orderEmbedding fun _ h ↦ h.1)

variable (α) in
/-- The intervals of the proper part, as proper intervals `[a, b]` with `b ≠ ⊤`. -/
def toUpperPart : NonemptyInterval (ProperPart α) ↪o upperPart α :=
  (infEquiv α).symm.toOrderEmbedding.trans (Subtype.orderEmbedding fun _ h ↦ h.2)

@[simp]
lemma coe_toLowerPart (I : NonemptyInterval (ProperPart α)) :
    (toLowerPart α I).val = ((infEquiv α).symm I).val := by
  simp [toLowerPart]

@[simp]
lemma coe_toUpperPart (I : NonemptyInterval (ProperPart α)) :
    (toUpperPart α I).val = ((infEquiv α).symm I).val := by
  simp [toUpperPart]

/-- If `α` has only one element, then it has no proper interval. -/
instance [Subsingleton α] : IsEmpty (ProperInterval α) :=
  ⟨fun I ↦ I.property (Subsingleton.elim _ _)⟩

/-- The interval `[⊥, ⊥]` of a nontrivial order is proper. -/
instance [Nontrivial α] : Nonempty (ProperInterval α) :=
  ⟨⟨.pure ⊥, NonemptyInterval.ne_top_iff.2 (.inr bot_ne_top)⟩⟩

section IsSimpleOrder

variable [IsSimpleOrder α]

/-- The proper intervals of a simple order have only one element, `⊥` or `⊤`. -/
lemma fst_eq_snd (I : ProperInterval α) : I.val.fst = I.val.snd := by
  obtain h | h := NonemptyInterval.ne_top_iff.1 I.property
  · have h' := (eq_bot_or_eq_top _).resolve_left h
    exact h'.trans (top_le_iff.1 (h'.symm.trans_le I.val.fst_le_snd)).symm
  · have h' := (eq_bot_or_eq_top _).resolve_right h
    exact (le_bot_iff.1 (I.val.fst_le_snd.trans_eq h')).trans h'.symm

/-- Two different proper intervals of a simple order are not comparable. -/
lemma le_iff_eq : I ≤ J ↔ I = J := by
  refine ⟨fun h ↦ ?_, Eq.le⟩
  have h' : I.val.fst = J.val.fst := le_antisymm
    ((I.fst_eq_snd.trans_le (le_iff.1 h).2).trans_eq J.fst_eq_snd.symm) (le_iff.1 h).1
  exact Subtype.ext (NonemptyInterval.ext (Prod.ext h'
    (I.fst_eq_snd.symm.trans (h'.trans J.fst_eq_snd))))

variable (α) in
open scoped Classical in
/-- A simple order has exactly two proper intervals: `[⊥, ⊥]`, which corresponds to `false`, and
`[⊤, ⊤]`, which corresponds to `true`. -/
noncomputable def equivBool : ProperInterval α ≃ Bool where
  toFun I := IsSimpleOrder.equivBool I.val.fst
  invFun b := ⟨.pure (IsSimpleOrder.equivBool.symm b),
    NonemptyInterval.ne_top_iff.2 (by cases b <;> simp)⟩
  left_inv I := Subtype.ext (NonemptyInterval.ext (Prod.ext
    (IsSimpleOrder.equivBool.symm_apply_apply _)
    ((IsSimpleOrder.equivBool.symm_apply_apply _).trans I.fst_eq_snd)))
  right_inv b := IsSimpleOrder.equivBool.apply_symm_apply b

@[simp]
lemma equivBool_symm_apply_false : ((equivBool α).symm false).val = .pure ⊥ := (rfl)

@[simp]
lemma equivBool_symm_apply_true : ((equivBool α).symm true).val = .pure ⊤ := (rfl)

@[simp]
lemma equivBool_apply_eq_true_iff : equivBool α I = true ↔ I.val.fst = ⊤ := by
  simp [equivBool]

end IsSimpleOrder

end ProperInterval

end TauCeti

namespace OrderIso

open TauCeti

variable {α β γ : Type*} [PartialOrder α] [BoundedOrder α] [PartialOrder β] [BoundedOrder β]
  [PartialOrder γ] [BoundedOrder γ]

/-- An isomorphism of bounded orders induces an isomorphism of their posets of proper intervals. -/
def properInterval (e : α ≃o β) : ProperInterval α ≃o ProperInterval β :=
  e.nonemptyInterval.subtypeEquiv fun _ ↦ (map_eq_top_iff e.nonemptyInterval).not.symm

@[simp]
lemma coe_properInterval_apply (e : α ≃o β) (I : ProperInterval α) :
    (e.properInterval I : NonemptyInterval β) = I.val.map (OrderHom.ofClass e) :=
  (OrderIso.subtypeEquiv_apply_coe _ _ I).trans (e.nonemptyInterval_apply I)

@[simp]
lemma properInterval_symm (e : α ≃o β) : e.properInterval.symm = e.symm.properInterval := by
  ext <;> simp [properInterval]

@[simp]
lemma properInterval_refl : (OrderIso.refl α).properInterval = .refl _ := by
  ext <;> simp

@[simp]
lemma properInterval_trans (e : α ≃o β) (e' : β ≃o γ) :
    (e.trans e').properInterval = e.properInterval.trans e'.properInterval := by
  ext <;> simp

/-- Isomorphisms of simple orders preserve the identification of the proper intervals with two
points. In particular, automorphisms of a simple order fix both of its proper intervals. -/
@[simp]
lemma equivBool_properInterval_apply [IsSimpleOrder α] [IsSimpleOrder β] (e : α ≃o β)
    (I : ProperInterval α) :
    ProperInterval.equivBool β (e.properInterval I) = ProperInterval.equivBool α I := by
  rw [Bool.eq_iff_iff]
  simp

lemma properInterval_mem_lowerPart_iff (e : α ≃o β) (I : ProperInterval α) :
    e.properInterval I ∈ ProperInterval.lowerPart β ↔ I ∈ ProperInterval.lowerPart α := by
  simp

lemma properInterval_mem_upperPart_iff (e : α ≃o β) (I : ProperInterval α) :
    e.properInterval I ∈ ProperInterval.upperPart β ↔ I ∈ ProperInterval.upperPart α := by
  simp

end OrderIso
