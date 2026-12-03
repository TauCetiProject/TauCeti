/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Closure

/-!
# Upper sets, lower sets, minimal elements, antichains and pseudocomplements

In a preorder with well-founded `<`, every element of an upper set `D` lies above some minimal
element of `D`, so `D` is the union of the upper cones `Set.Ici a` over its minimal elements.

Consequently, in a partial order with well-founded `<` (for instance a finite one), an upper set is
determined by its set of minimal elements, which is an antichain, and every antichain arises this
way from its upper closure. Upper sets also correspond to monotone maps into `Bool`, through their
indicator functions. Together these identify the monotone Boolean functions on a finite partial
order with its antichains, which is how Dedekind numbers are counted in two ways.

The lower sets of a preorder form a frame, so each lower set `s` has a Heyting complement
(pseudocomplement) `sᶜ`, the largest lower set disjoint from `s`. It consists of the elements none
of whose lower bounds lie in `s`. It differs from the set-theoretic complement `LowerSet.compl s`,
which is an upper set.

## Main definitions

* `UpperSet.equivMonotoneBool`: upper sets of a preorder correspond to monotone maps into `Bool`.
* `UpperSet.equivAntichain`: in a partial order with well-founded `<`, upper sets correspond to
  antichains, sending an upper set to its minimal elements and an antichain to its upper closure.

## Main results

* `IsUpperSet.biUnion_Ici_minimal`: an upper set in a preorder with `WellFoundedLT` equals
  `⋃ a ∈ {a | Minimal (· ∈ D) a}, Set.Ici a`.
* `LowerSet.mem_compl_iff_forall_le_notMem`: `a ∈ sᶜ` if and only if no `b ≤ a` lies in `s`.
* `LowerSet.mem_compl_compl_iff_forall_le_exists_le_mem`: `a ∈ sᶜᶜ` if and only if every
  `b ≤ a` lies above an element of `s`.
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

end IsUpperSet

namespace UpperSet

variable {α : Type*}

section Preorder

variable [Preorder α]

open scoped Classical in
/-- Upper sets of a preorder `α` correspond to monotone maps `α → Bool`, where `false < true`: an
upper set is sent to its indicator function, and a monotone map to the set where it is `true`. -/
noncomputable def equivMonotoneBool : UpperSet α ≃ {f : α → Bool // Monotone f} where
  toFun u := ⟨fun x ↦ decide (x ∈ u), fun _ _ hxy ↦ Bool.le_iff_imp.2 fun h ↦
    decide_eq_true (u.upper hxy (of_decide_eq_true h))⟩
  invFun f := ⟨{x | f.val x = true}, fun _ _ hxy hx ↦
    le_antisymm (Bool.le_true _) (hx ▸ f.property hxy)⟩
  left_inv _ := SetLike.coe_injective <| Set.ext fun _ ↦ decide_eq_true_iff
  right_inv _ := Subtype.ext <| funext fun _ ↦ Bool.decide_eq_true

open scoped Classical in
@[simp]
theorem equivMonotoneBool_apply_eq_true {u : UpperSet α} {x : α} :
    (equivMonotoneBool u).val x = true ↔ x ∈ u :=
  decide_eq_true_iff

@[simp]
theorem mem_equivMonotoneBool_symm {f : {f : α → Bool // Monotone f}} {x : α} :
    x ∈ equivMonotoneBool.symm f ↔ f.val x = true :=
  Iff.rfl

end Preorder

section PartialOrder

variable [PartialOrder α] [WellFoundedLT α]

/-- In a partial order with well-founded `<`, upper sets correspond to antichains: an upper set is
sent to its set of minimal elements, and an antichain to its upper closure. -/
def equivAntichain : UpperSet α ≃ {s : Set α // IsAntichain (· ≤ ·) s} where
  toFun u := ⟨{x | Minimal (· ∈ u) x}, setOfPred_minimal_antichain _⟩
  invFun s := upperClosure s.val
  left_inv u := SetLike.coe_injective <| by
    rw [coe_upperClosure]
    exact u.upper.biUnion_Ici_minimal
  right_inv s := Subtype.ext <| Set.ext fun _ ↦ s.property.minimal_mem_upperClosure_iff_mem

@[simp]
theorem mem_equivAntichain {u : UpperSet α} {x : α} :
    x ∈ (equivAntichain u).val ↔ Minimal (· ∈ u) x :=
  Iff.rfl

@[simp]
theorem equivAntichain_symm_apply (s : {s : Set α // IsAntichain (· ≤ ·) s}) :
    equivAntichain.symm s = upperClosure s.val :=
  (rfl)

end PartialOrder

end UpperSet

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

end LowerSet
