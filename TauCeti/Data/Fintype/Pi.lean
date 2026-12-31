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

The graph of a map `i : κ → ι` on a finite type is the finite set of the pairs `(j, i j)`
(`Function.finsetGraph`). It determines the map and has as many elements as `κ`. A product over the
graph is a product over `κ`.

## Main results

* `Fintype.mem_piFinset_iff_of_unique`: membership in a box of maps on a type with one element.
* `Fintype.prod_fun_of_unique`, `Fintype.sum_fun_of_unique`: products and sums over the maps on a
  type with one element.
* `Fintype.card_filter_forall_curry_mem`: the number of maps on `β × κ` whose rows lie in
  prescribed sets.
* `Function.finsetGraph_injective`, `Function.card_finsetGraph`: distinct maps have distinct graphs.
  Each graph has as many elements as the index type.
* `Function.prod_finsetGraph`, `Function.sum_finsetGraph`: products and sums over a graph reduce to
  products and sums over the index type.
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

namespace Function

variable {κ ι : Type*} [Fintype κ]

/-- The finite set of the pairs `(j, i j)`, the graph of `i : κ → ι`. These sets are the
transversals of the blocks `{j} × ι`: they have exactly one element in each block. A product of one
member from each of finitely many families is the product of the members with index in such a
set. -/
def finsetGraph (i : κ → ι) : Finset (κ × ι) :=
  Finset.univ.map ⟨fun j ↦ (j, i j), fun _ _ h ↦ congrArg Prod.fst h⟩

@[simp]
theorem mem_finsetGraph {i : κ → ι} {q : κ × ι} : q ∈ i.finsetGraph ↔ i q.1 = q.2 :=
  Finset.mem_map.trans
    ⟨by rintro ⟨j, -, rfl⟩; rfl, fun h ↦ ⟨q.1, Finset.mem_univ _, Prod.ext rfl h⟩⟩

theorem finsetGraph_injective : Injective (finsetGraph : (κ → ι) → Finset (κ × ι)) :=
  fun i i' h ↦ funext fun j ↦ (mem_finsetGraph.1 (h ▸ mem_finsetGraph.2 rfl :
    (j, i j) ∈ i'.finsetGraph)).symm

@[simp]
theorem finsetGraph_inj {i i' : κ → ι} : i.finsetGraph = i'.finsetGraph ↔ i = i' :=
  finsetGraph_injective.eq_iff

/-- The graph of a map has one element for each index. -/
@[simp]
theorem card_finsetGraph (i : κ → ι) : i.finsetGraph.card = Fintype.card κ :=
  Finset.card_map _

/-- The product over the pairs `(j, i j)` is the product over `j`. -/
@[to_additive (attr := simp) /-- The sum over the pairs `(j, i j)` is the sum over `j`. -/]
theorem prod_finsetGraph {M : Type*} [CommMonoid M] (i : κ → ι) (f : κ × ι → M) :
    ∏ q ∈ i.finsetGraph, f q = ∏ j, f (j, i j) :=
  Finset.prod_map _ _ _

end Function
