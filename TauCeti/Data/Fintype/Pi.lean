/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Boxes of maps

On an index type with exactly one element, a map lies in the box `Fintype.piFinset t` exactly when
its value at the default index lies in the coordinate set there
(`Fintype.mem_piFinset_iff_of_unique`), and a product over all maps `ι → β` is the product over
the constant maps (`Fintype.prod_fun_of_unique`). On a product index type `β × κ`, the maps whose
curried rows `Function.curry x b` lie in prescribed sets `S b` are counted by `∏ b, #(S b)`
(`Fintype.card_filter_forall_curry_mem`).

## Main results

* `Fintype.mem_piFinset_iff_of_unique`: membership in a box of maps on a type with one element.
* `Fintype.prod_fun_of_unique`, `Fintype.sum_fun_of_unique`: products and sums over the maps on a
  type with one element.
* `Fintype.card_filter_forall_curry_mem`: the number of maps on `β × κ` whose rows lie in
  prescribed sets.
-/

public section

namespace Fintype

/-- On an index type with exactly one element, a map lies in the box `piFinset t` exactly when its
value at the default index lies in the coordinate set there. -/
@[grind =]
theorem mem_piFinset_iff_of_unique {ι : Type*} [DecidableEq ι] [Fintype ι] [Unique ι]
    {κ : ι → Type*} {t : ∀ i, Finset (κ i)} {f : ∀ i, κ i} :
    f ∈ piFinset t ↔ f default ∈ t default := by
  simp [mem_piFinset, Unique.forall_iff]

/-- On an index type with exactly one element, a product over all maps `ι → β` is the product over
the constant maps. -/
@[to_additive /-- On an index type with exactly one element, a sum over all maps `ι → β` is the
sum over the constant maps. -/]
theorem prod_fun_of_unique {ι β M : Type*} [Unique ι] [Fintype β] [Fintype (ι → β)]
    [CommMonoid M] (f : (ι → β) → M) :
    ∏ v, f v = ∏ b, f fun _ ↦ b :=
  prod_equiv (Equiv.funUnique ι β) _ _ fun v ↦
    congrArg f (funext fun i ↦ congrArg v (Unique.eq_default i))

/-- The number of maps `x : β × κ → α` whose row `Function.curry x b` lies in `S b` for every
`b` is the product of the cardinalities of the sets `S b`. -/
theorem card_filter_forall_curry_mem {β κ α : Type*} [Fintype β] [Fintype κ] [Fintype α]
    [DecidableEq β] [DecidableEq κ] [DecidableEq α] (S : β → Finset (κ → α)) :
    Finset.card {x : β × κ → α | ∀ b, Function.curry x b ∈ S b} = ∏ b, (S b).card := by
  rw [← card_piFinset]
  exact Finset.card_equiv (Equiv.curry β κ α) fun x ↦ by simp [mem_piFinset]

end Fintype
