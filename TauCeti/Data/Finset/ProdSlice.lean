/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import TauCeti.Data.Fin.Sum

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Slices of a finite set of pairs

The slice at `i` of a finite set `B` of pairs `(i, x)` is the finite set `{x | (i, x) ∈ B}` of the
second coordinates that occur with first coordinate `i`. It is the finite form of the preimage
`Prod.mk i ⁻¹' B`, defined by `Finset.filterMap` like Mathlib's `Finset.toLeft` and
`Finset.toRight`, so that it is computable, unlike `Finset.preimage`. A set of pairs is determined
by its slices, taking slices commutes with unions, intersections and differences, and the sizes of
the slices add up to the size of the set. For the first coordinates in `Fin 2`, a set of pairs
amounts to a finite subset of `α ⊕ α`, the disjoint union of its two slices.

## Main declarations

* `Finset.prodSlice`: the slice of a finite set of pairs at a first coordinate.
* `Finset.ext_prodSlice`: a finite set of pairs is determined by its slices.
* `Finset.map_sectR_prodSlice`: with only one first coordinate, a finite set of pairs is recovered
  from its slice.
* `Finset.sum_card_prodSlice`: the sizes of the slices add up to the size of the set.
* `Finset.card_filter_insert_product`: for `a ∉ s`, the filtered count in `insert a s ×ˢ t`
  is the sum of the filtered counts in the slice at `a` and in `s ×ˢ t`.
* `Finset.card_prodSlice_image`: a map that is injective on a set of pairs and preserves first
  coordinates preserves the sizes of the slices.
* `Finset.disjSum_prodSlice_injective`: a finite subset of `Fin 2 × α` is determined by the disjoint
  union of its two slices.
* `Finset.filter_sumEquivProdFinTwo_trans_prodComm_mem`,
  `Finset.image_sumEquivProdFinTwo_trans_prodComm`: the finite subsets of `α ⊕ α` and of `Fin 2 × α`
  that correspond under `TauCeti.sumEquivProdFinTwo`, followed by the exchange of the coordinates.

## References

* The definition of the slice, its membership criterion and its monotonicity follow
  `EnumerativeCombinatorics.pairSlice` of `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics.mem_pairSlice` and `EnumerativeCombinatorics.pairSlice_mono` of
  `EnumerativeCombinatorics/ExponentialFormula/RPartitionBasic.lean`, and
  `Finset.card_prodSlice` and `Finset.card_prodSlice_image` follow
  `EnumerativeCombinatorics.card_pairSlice` and `EnumerativeCombinatorics.card_pairSlice_image` of
  `EnumerativeCombinatorics/ExponentialFormula/RPartition.lean`, by Colin Defant, in the
  formalization of Stanley's book by Axiom Math (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
* The set of pairs with two given slices, in `Finset.image_sumEquivProdFinTwo_trans_prodComm`,
  follows `EnumerativeCombinatorics.pairSlice_union_product_zero` and
  `EnumerativeCombinatorics.pairSlice_union_product_one` of
  `EnumerativeCombinatorics/ExponentialFormula/LineSumComponent.lean` in the same formalization.
-/

public section

namespace Finset

variable {ι α κ : Type*} [DecidableEq ι] {B C : Finset (ι × α)} {i : ι} {x : α}

/-- The slice at `i` of a finite set `B` of pairs: the finite set `{x | (i, x) ∈ B}`. -/
def prodSlice (B : Finset (ι × α)) (i : ι) : Finset α :=
  B.filterMap (fun p => if p.1 = i then some p.2 else none) (by
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq]
    exact fun p q x hp hq => Prod.ext (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm))

@[simp, grind =]
theorem mem_prodSlice : x ∈ B.prodSlice i ↔ (i, x) ∈ B := by
  simp [prodSlice]

/-- The slice at `i` is the preimage under `x ↦ (i, x)`. -/
@[simp, norm_cast]
theorem coe_prodSlice (B : Finset (ι × α)) (i : ι) :
    (B.prodSlice i : Set α) = Prod.mk i ⁻¹' (B : Set (ι × α)) :=
  Set.ext fun _ => by simp

/-- Two finite sets of pairs with the same slices are equal. -/
theorem ext_prodSlice (h : ∀ i, B.prodSlice i = C.prodSlice i) : B = C :=
  Finset.ext fun ⟨i, x⟩ => by simpa using Finset.ext_iff.1 (h i) x

@[simp]
theorem prodSlice_empty (i : ι) : (∅ : Finset (ι × α)).prodSlice i = ∅ := by
  ext; simp

@[simp]
theorem prodSlice_univ [Fintype ι] [Fintype α] (i : ι) :
    (univ : Finset (ι × α)).prodSlice i = univ := by
  ext; simp

@[simp]
theorem prodSlice_singleton (p : ι × α) (i : ι) :
    ({p} : Finset (ι × α)).prodSlice i = if p.1 = i then {p.2} else ∅ := by
  ext
  grind

@[simp]
theorem prodSlice_product (s : Finset ι) (t : Finset α) (i : ι) :
    (s ×ˢ t).prodSlice i = if i ∈ s then t else ∅ := by
  ext
  split_ifs with h <;> simp [h]

/-- The set of the pairs `(j, x)` with `x ∈ t` has the slice `t` at `j` and no other nonempty
slice. -/
@[simp]
theorem prodSlice_map_sectR (t : Finset α) (j i : ι) :
    (t.map (Function.Embedding.sectR j α)).prodSlice i = if j = i then t else ∅ := by
  ext
  split_ifs with h <;> simp [h]

/-- With only one first coordinate `i`, a finite set of pairs consists of the pairs `(i, x)` with
`x` in its slice at `i`. -/
@[simp]
theorem map_sectR_prodSlice [Subsingleton ι] (B : Finset (ι × α)) (i : ι) :
    (B.prodSlice i).map (Function.Embedding.sectR i α) = B := by
  ext ⟨j, x⟩
  simp [Subsingleton.elim j i]

/-- Taking the slice at `i` is monotone. -/
@[gcongr]
theorem prodSlice_subset_prodSlice (h : B ⊆ C) (i : ι) : B.prodSlice i ⊆ C.prodSlice i :=
  fun _ hx => mem_prodSlice.2 (h (mem_prodSlice.1 hx))

section Lattice

variable [DecidableEq α]

@[simp]
theorem prodSlice_union (B C : Finset (ι × α)) (i : ι) :
    (B ∪ C).prodSlice i = B.prodSlice i ∪ C.prodSlice i := by
  ext; simp

@[simp]
theorem prodSlice_inter (B C : Finset (ι × α)) (i : ι) :
    (B ∩ C).prodSlice i = B.prodSlice i ∩ C.prodSlice i := by
  ext; simp

@[simp]
theorem prodSlice_sdiff (B C : Finset (ι × α)) (i : ι) :
    (B \ C).prodSlice i = B.prodSlice i \ C.prodSlice i := by
  ext; simp

@[simp]
theorem prodSlice_biUnion (s : Finset κ) (f : κ → Finset (ι × α)) (i : ι) :
    (s.biUnion f).prodSlice i = s.biUnion fun k => (f k).prodSlice i := by
  ext; simp

end Lattice

/-- The sizes of the slices of a finite set of pairs add up to its size. -/
theorem sum_card_prodSlice [Fintype ι] (B : Finset (ι × α)) : ∑ i, #(B.prodSlice i) = #B := by
  simp only [card_eq_sum_ones]
  exact (sum_finset_product B univ B.prodSlice (by simp) (f := fun _ => 1)).symm

/-- The slice at `i` has as many elements as there are pairs with first coordinate `i`. -/
theorem card_prodSlice (B : Finset (ι × α)) (i : ι) : #(B.prodSlice i) = #{p ∈ B | p.1 = i} :=
  card_nbij' (fun x => (i, x)) Prod.snd (by simp [Set.MapsTo]) (by grind [Set.MapsTo])
    (by simp [Set.LeftInvOn]) (by grind [Set.LeftInvOn])

/-- For `a ∉ s`, the pairs in `insert a s ×ˢ t` satisfying `p` are those with first entry `a` and
those in `s ×ˢ t`. -/
theorem card_filter_insert_product {s : Finset ι} {a : ι} (ha : a ∉ s) (t : Finset κ)
    (p : ι × κ → Prop) [DecidablePred p] :
    #{x ∈ insert a s ×ˢ t | p x} = #{b ∈ t | p (a, b)} + #{x ∈ s ×ˢ t | p x} := by
  simp only [card_filter, sum_product, sum_insert ha]

/-- The image of a finite set of pairs under a map that is injective on it and preserves first
coordinates has slices of the same sizes. -/
theorem card_prodSlice_image {β : Type*} [DecidableEq β] {f : ι × α → ι × β}
    (hf : Set.InjOn f B) (hfst : ∀ p ∈ B, (f p).1 = p.1) (i : ι) :
    #((B.image f).prodSlice i) = #(B.prodSlice i) := by
  rw [card_prodSlice, card_prodSlice, filter_image,
    card_image_of_injOn (hf.mono (coe_subset.2 (filter_subset _ _))),
    filter_congr fun p hp => by rw [hfst p hp]]

section FinTwo

/-- A finite set of pairs with first coordinates in `Fin 2` is determined by the disjoint union of
its two slices. -/
theorem disjSum_prodSlice_injective :
    Function.Injective fun B : Finset (Fin 2 × α) =>
      (B.prodSlice 0).disjSum (B.prodSlice 1) := fun B C h => by
  obtain ⟨h0, h1⟩ := disjSum_inj.1 h
  exact ext_prodSlice (Fin.forall_fin_two.2 ⟨h0, h1⟩)

variable [DecidableEq α]

/-- The points of `α ⊕ α` whose pairs lie in `B` are the disjoint union of the two slices of
`B`. -/
theorem filter_sumEquivProdFinTwo_trans_prodComm_mem [Fintype α] (B : Finset (Fin 2 × α)) :
    ({x | (TauCeti.sumEquivProdFinTwo α).trans (Equiv.prodComm α (Fin 2)) x ∈ B} :
        Finset (α ⊕ α)) = (B.prodSlice 0).disjSum (B.prodSlice 1) := by
  ext (x | x) <;> rw [mem_filter_univ] <;> simp

/-- The pairs of the points of a finite subset `B` of `α ⊕ α` are the pairs `(0, x)` for `x` in the
left part of `B` and the pairs `(1, x)` for `x` in the right part. -/
theorem image_sumEquivProdFinTwo_trans_prodComm (B : Finset (α ⊕ α)) :
    B.image ((TauCeti.sumEquivProdFinTwo α).trans (Equiv.prodComm α (Fin 2))) =
      B.toLeft.map (Function.Embedding.sectR 0 α) ∪
        B.toRight.map (Function.Embedding.sectR 1 α) := by
  ext p
  obtain ⟨x | x, rfl⟩ :=
    ((TauCeti.sumEquivProdFinTwo α).trans (Equiv.prodComm α (Fin 2))).surjective p <;> simp

end FinTwo

end Finset
