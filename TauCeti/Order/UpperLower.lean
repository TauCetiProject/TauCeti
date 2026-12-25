/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.Heyting.Regular
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Upper sets, lower sets, minimal elements, and pseudocomplements

In a preorder with well-founded `<`, every element of an upper set `D` lies above some minimal
element of `D`, so `D` is the union of the upper cones `Set.Ici a` over its minimal elements.

The lower sets of a preorder form a frame, so each lower set `s` has a Heyting complement
(pseudocomplement) `sᶜ`, the largest lower set disjoint from `s`. It consists of the elements none
of whose lower bounds lie in `s`. It differs from the set-theoretic complement `LowerSet.compl s`,
which is an upper set.

Upper sets correspond to monotone Boolean functions through their characteristic functions.
When `<` is well-founded, taking minimal elements also gives a bijection between upper sets
and antichains. These descriptions let us count monotone functions by counting antichains.

## Main results

* `IsUpperSet.biUnion_Ici_minimal`: an upper set in a preorder with `WellFoundedLT` equals
  `⋃ a ∈ {a | Minimal (· ∈ D) a}, Set.Ici a`.
* `IsUpperSet.eq_empty_or_univ_or_Ioi_or_Ici`: an upper set in a conditionally complete linear
  order is empty, the whole space, an open ray `Set.Ioi a` or a closed ray `Set.Ici a`.
* `TauCeti.monotoneBoolEquivUpperSet`: monotone functions `α → Bool` correspond to upper sets
  in a preorder.
* `TauCeti.upperSetEquivAntichains`: upper sets correspond to antichains for `≤` in a partial
  order with `WellFoundedLT`.
* `TauCeti.mem_compl_upperClosure_iff_forall_lt`: in a linear order, the largest lower set
  disjoint from a set `s` consists of the elements below every element of `s`.
* `LowerSet.mem_compl_iff_forall_le_notMem`: `a ∈ sᶜ` if and only if no `b ≤ a` lies in `s`.
* `LowerSet.mem_compl_compl_iff_forall_le_exists_le_mem`: `a ∈ sᶜᶜ` if and only if every
  `b ≤ a` lies above an element of `s`.
* `LowerSet.isRegular_iff`: `s` is regular, `sᶜᶜ = s`, if and only if it contains every `a` each
  of whose lower bounds lies above an element of `s`.
* `LowerSet.isCoinitial_union_compl`: every element lies above an element of `s` or of `sᶜ`.
* `LowerSet.orderIsoFinset`: in a finite discrete partial order, the lower sets correspond to the
  finite subsets.
-/

public section

namespace IsUpperSet

/-- An upward-closed set `D` in a preorder with well-founded `<` is the union of the cones
`Set.Ici a` over its minimal elements `{a | Minimal (· ∈ D) a}`. -/
theorem biUnion_Ici_minimal {α : Type*} [Preorder α] [WellFoundedLT α]
    {D : Set α} (hD : IsUpperSet D) : ⋃ a ∈ {a | Minimal (· ∈ D) a}, Set.Ici a = D := by
  ext c
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Ici, exists_prop]
  exact ⟨fun ⟨_, hmin, hle⟩ ↦ hD hle hmin.prop,
    fun hc ↦ let ⟨a, hle, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) c hc; ⟨a, hmin, hle⟩⟩

/-- An upper set in a conditionally complete linear order is empty, the whole space, an open ray
`Set.Ioi a` or a closed ray `Set.Ici a`. -/
theorem eq_empty_or_univ_or_Ioi_or_Ici {α : Type*} [ConditionallyCompleteLinearOrder α]
    {U : Set α} (hU : IsUpperSet U) :
    U = ∅ ∨ U = Set.univ ∨ ∃ a, U = Set.Ioi a ∨ U = Set.Ici a := by
  rcases U.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · exact Or.inl h
  by_cases hb : BddBelow U
  · refine Or.inr (Or.inr ⟨sInf U, ?_⟩)
    have hIoi : Set.Ioi (sInf U) ⊆ U := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨u, hu⟩ hx
      exact hU hyx.le hy
    rcases Set.mem_Ici_Ioi_of_subset_of_subset hIoi fun x hx ↦ csInf_le hb hx with h | h
    · exact Or.inr h
    · exact Or.inl h
  · refine Or.inr (Or.inl (Set.eq_univ_of_forall fun x ↦ ?_))
    obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.1 hb x
    exact hU hyx.le hy

end IsUpperSet

namespace TauCeti

open Classical in
/-- A monotone Boolean function is determined by the upper set where it is true. -/
noncomputable def monotoneBoolEquivUpperSet (α : Type*) [Preorder α] :
    {f : α → Bool // Monotone f} ≃ UpperSet α where
  toFun f := ⟨{x | f.val x = true}, fun _ _ hxy hx ↦ Bool.le_iff_imp.1 (f.property hxy) hx⟩
  invFun s := ⟨fun x ↦ decide (x ∈ s), fun _ _ hxy ↦ by
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact s.upper hxy⟩
  left_inv f := by
    ext x
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (UpperSet.mem_mk _))
  right_inv s := by
    ext x
    simp

/-- Membership in the upper set associated to a monotone Boolean function. -/
@[simp] theorem mem_monotoneBoolEquivUpperSet {α : Type*} [Preorder α]
    (f : {f : α → Bool // Monotone f}) (x : α) :
    x ∈ monotoneBoolEquivUpperSet α f ↔ f.val x = true := Iff.rfl

/-- The characteristic function of an upper set is true exactly on that upper set. -/
@[simp] theorem monotoneBoolEquivUpperSet_symm_apply_eq_true {α : Type*} [Preorder α]
    (s : UpperSet α) (x : α) :
    ((monotoneBoolEquivUpperSet α).symm s).val x = true ↔ x ∈ s := by
  classical
  simp [monotoneBoolEquivUpperSet]

/-- In a partial order with well-founded `<`, an upper set is uniquely determined by its
antichain of minimal elements; the inverse takes upward closure. -/
noncomputable def upperSetEquivAntichains (α : Type*) [PartialOrder α] [WellFoundedLT α] :
    UpperSet α ≃ {s : Set α // IsAntichain (· ≤ ·) s} where
  toFun s := ⟨{x | Minimal (· ∈ s) x}, setOfPred_minimal_antichain _⟩
  invFun s := upperClosure s.val
  left_inv s := by
    apply SetLike.coe_injective
    rw [coe_upperClosure]
    exact s.upper.biUnion_Ici_minimal
  right_inv s := by
    apply Subtype.ext
    exact Set.ext fun x ↦ s.property.minimal_mem_upperClosure_iff_mem

/-- The antichain associated to an upper set consists of its minimal elements. -/
@[simp] theorem mem_upperSetEquivAntichains {α : Type*} [PartialOrder α] [WellFoundedLT α]
    (s : UpperSet α) (x : α) :
    x ∈ (upperSetEquivAntichains α s).val ↔ Minimal (· ∈ s) x := Iff.rfl

/-- The upper set generated by an antichain consists of the elements above one of its members. -/
@[simp] theorem mem_upperSetEquivAntichains_symm {α : Type*} [PartialOrder α] [WellFoundedLT α]
    (s : {s : Set α // IsAntichain (· ≤ ·) s}) (x : α) :
    x ∈ (upperSetEquivAntichains α).symm s ↔ ∃ a ∈ s.val, a ≤ x := mem_upperClosure

/-- In a linear order, the complement of the upper closure of `s`, which is the largest lower set
disjoint from `s`, consists of the elements strictly below every element of `s`. -/
theorem mem_compl_upperClosure_iff_forall_lt {α : Type*} [LinearOrder α] {s : Set α} {a : α} :
    a ∈ (upperClosure s).compl ↔ ∀ b ∈ s, a < b := by
  simp only [UpperSet.mem_compl_iff, mem_upperClosure, not_exists, not_and, not_le]

end TauCeti

namespace LowerSet

variable {α : Type*} [Preorder α] {s : LowerSet α} {a : α}

/-- The Heyting complement (pseudocomplement) of a lower set `s` consists of the elements none of
whose lower bounds lie in `s`. -/
theorem mem_compl_iff_forall_le_notMem : a ∈ sᶜ ↔ ∀ b ≤ a, b ∉ s := by
  rw [← Iic_le, le_compl_iff_disjoint_right, disjoint_iff_inf_le, ← coe_subset_coe]
  simp only [coe_inf, coe_bot, Set.subset_def, Set.mem_inter_iff, SetLike.mem_coe, mem_Iic_iff,
    Set.mem_empty_iff_false, imp_false, not_and]

/-- The double pseudocomplement of a lower set `s` consists of the elements each of whose lower
bounds lies above some element of `s`. -/
theorem mem_compl_compl_iff_forall_le_exists_le_mem : a ∈ sᶜᶜ ↔ ∀ b ≤ a, ∃ c ≤ b, c ∈ s := by
  simp only [mem_compl_iff_forall_le_notMem, not_forall, not_not, exists_prop]

/-- A lower set `s` is regular, `sᶜᶜ = s`, if and only if it contains every element each of whose
lower bounds lies above an element of `s`. -/
theorem isRegular_iff : Heyting.IsRegular s ↔ ∀ a, (∀ b ≤ a, ∃ c ≤ b, c ∈ s) → a ∈ s := by
  rw [Heyting.IsRegular, le_antisymm_iff, and_iff_left le_compl_compl, ← coe_subset_coe,
    Set.subset_def]
  simp only [SetLike.mem_coe, mem_compl_compl_iff_forall_le_exists_le_mem]

/-- A lower set together with its pseudocomplement is coinitial: an element not in `sᶜ` lies above
an element of `s`. In forcing, the conditions that force a property or are incompatible with all
conditions forcing it are dense. -/
theorem isCoinitial_union_compl (s : LowerSet α) : IsCoinitial ((s : Set α) ∪ ↑sᶜ) := fun a ↦ by
  by_cases h : a ∈ sᶜ
  · exact ⟨a, .inr h, le_rfl⟩
  · obtain ⟨b, hba, hb⟩ := by simpa [mem_compl_iff_forall_le_notMem] using h
    exact ⟨b, .inl hb, hba⟩

end LowerSet

namespace LowerSet

/-- In a finite discrete partial order, every subset is a lower set, giving an order isomorphism
between `LowerSet α` and `Finset α`. -/
noncomputable def orderIsoFinset (α : Type*) [PartialOrder α] [IsDiscreteOrder α] [Finite α] :
    LowerSet α ≃o Finset α where
  toFun I := (Set.toFinite (I : Set α)).toFinset
  invFun s := ⟨(s : Set α), fun _ _ hle hx => IsDiscreteOrder.eq_of_le hle ▸ hx⟩
  left_inv I := SetLike.ext fun x => by simp
  right_inv s := Finset.ext fun x => (Set.Finite.mem_toFinset _).trans Finset.mem_coe
  map_rel_iff' := fun {I J} =>
    ⟨fun h x hx => (Set.Finite.mem_toFinset _).1 (h ((Set.Finite.mem_toFinset _).2 hx)),
      fun h x hx => (Set.Finite.mem_toFinset _).2 (h ((Set.Finite.mem_toFinset _).1 hx))⟩

/-- An element belongs to `orderIsoFinset α I` if and only if it belongs to `I`. -/
@[simp]
theorem mem_orderIsoFinset {α : Type*} [PartialOrder α] [IsDiscreteOrder α] [Finite α]
    {I : LowerSet α} {x : α} : x ∈ orderIsoFinset α I ↔ x ∈ I := by
  simp [orderIsoFinset]

/-- An element belongs to `(orderIsoFinset α).symm s` if and only if it belongs to `s`. -/
@[simp]
theorem mem_orderIsoFinset_symm {α : Type*} [PartialOrder α] [IsDiscreteOrder α] [Finite α]
    {s : Finset α} {x : α} : x ∈ (orderIsoFinset α).symm s ↔ x ∈ s :=
  Iff.rfl

end LowerSet
