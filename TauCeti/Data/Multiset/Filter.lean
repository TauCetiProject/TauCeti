/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Finset.Max

/-!
# Filtering a finite sum of multisets

A map preserving a multiset and a predicate on its members preserves the multiset filtered
by that predicate.

Filtering a multiset is additive, so it distributes over a finite sum of multisets. Mathlib
records the binary case as `Multiset.filter_add`; this file records the finite-sum case, used to
recover the part of a concatenated unordered tuple lying in a given set from the parts of its
summands. Conversely, a multiset is the sum of its parts cut out by a family of predicates of
which each element satisfies exactly one (`Multiset.sum_filter_eq_self`).

It also counts the factors of a product of `if p x then a else 1` over a multiset: the product is
`a` raised to the number of elements satisfying `p`. More generally, a product over the elements
satisfying `p` is a product over all elements with the others replaced by `1`
(`Multiset.prod_map_filter`), and the product of a function equal to `1` where `g = c` splits
into the products over the elements with `g < c` and with `c < g`
(`Multiset.prod_map_eq_filter_lt_mul_filter_lt`). Finally, filtering a multiset of pairs on the
second coordinate and projecting to the first recovers the multiplicities of the pairs
(`Multiset.count_map_fst_filter_snd_eq`). In particular, tagging the elements of a family of
multisets `μ j` with an injective label `g j` and adding them up, the part with label `g i`
recovers `μ i` (`Multiset.map_fst_filter_sum_map_prodMk`).

Summing the multiplicities of the distinct elements satisfying `p` counts the elements satisfying
`p` (`Multiset.sum_filter_count_eq_countP`), the multiset form of Mathlib's
`Finset.sum_filter_count_eq_countP` for lists.

In a linear order, the cardinality splits into the counts above, below, and at a given element
(`Multiset.card_eq_countP_gt_add_countP_lt_add_count`), and a multiset is determined by the
numbers of its elements at least `a`, for `a` ranging over its elements
(`Multiset.eq_of_forall_mem_countP_le_eq`).
-/

public section

namespace Multiset

/-- The cardinality of a multiset is the number of elements above `a`, below `a`, and equal to
`a`, counted with multiplicity. -/
theorem card_eq_countP_gt_add_countP_lt_add_count {α : Type*} [LinearOrder α]
    (s : Multiset α) (a : α) :
    s.card = s.countP (a < ·) + s.countP (· < a) + s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rcases lt_trichotomy b a with h | h | h
    · simp [h, h.not_gt, h.ne.symm, ih, add_comm, add_left_comm]
    · simp [h, ih, add_assoc, add_comm, add_left_comm]
    · simp [h, h.not_gt, h.ne, ih, add_assoc, add_comm, add_left_comm]

/-- **A multiset in a linear order is determined by its upper counts.** If, for every element `a`
of `s` or `t`, the multisets `s` and `t` have the same number of elements at least `a`, then
`s = t`. -/
theorem eq_of_forall_mem_countP_le_eq {α : Type*} [LinearOrder α] {s t : Multiset α}
    (h : ∀ a ∈ s + t, s.countP (a ≤ ·) = t.countP (a ≤ ·)) : s = t := by
  classical
  have hsplit (u : Multiset α) (a : α) : u.countP (a ≤ ·) = u.count a + u.countP (a < ·) := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons b u ih =>
      rcases lt_trichotomy a b with hab | rfl | hab
      · simp [hab, hab.le, count_cons_of_ne hab.ne, ih, add_assoc]
      · simp [ih, add_assoc, add_comm, add_left_comm]
      · simp [hab.not_ge, hab.not_gt, count_cons_of_ne hab.ne', ih]
  ext a
  by_cases ha : a ∈ s + t
  · -- Above `a`, the least element `b` of `s + t` past `a` turns `a < ·` into `b ≤ ·`.
    have hlt : s.countP (a < ·) = t.countP (a < ·) := by
      rcases ((s + t).toFinset.filter (a < ·)).eq_empty_or_nonempty with hU | hU
      · have hno (x : α) (hx : x ∈ s + t) : ¬a < x := fun hax ↦
          (Finset.notMem_empty x) (hU ▸ Finset.mem_filter.2 ⟨mem_toFinset.2 hx, hax⟩)
        rw [countP_eq_zero.2 fun x hx ↦ hno x (mem_add.2 (Or.inl hx)),
          countP_eq_zero.2 fun x hx ↦ hno x (mem_add.2 (Or.inr hx))]
      · obtain ⟨hbst, hab⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hU)
        have hiff (x : α) (hx : x ∈ s + t) : (a < x) = (_ ≤ x) := propext
          ⟨fun hax ↦ Finset.min'_le _ x (Finset.mem_filter.2 ⟨mem_toFinset.2 hx, hax⟩),
            hab.trans_le⟩
        rw [countP_congr rfl fun x hx ↦ hiff x (mem_add.2 (Or.inl hx)),
          countP_congr rfl fun x hx ↦ hiff x (mem_add.2 (Or.inr hx)),
          h _ (mem_toFinset.1 hbst)]
    have := h a ha
    rw [hsplit, hsplit, hlt] at this
    omega
  · rw [count_eq_zero.2 fun has ↦ ha (mem_add.2 (Or.inl has)),
      count_eq_zero.2 fun hat ↦ ha (mem_add.2 (Or.inr hat))]

/-- A map that fixes a multiset and preserves a predicate on its members also fixes the
filtered multiset. -/
theorem map_filter_eq_filter_of_map_eq_self {α : Type*} {s : Multiset α} {f : α → α}
    (hs : s.map f = s) (P : α → Prop) [DecidablePred P] (hP : ∀ x ∈ s, P (f x) ↔ P x) :
    (s.filter P).map f = s.filter P := by
  have hm := congrArg (Multiset.filter P) hs
  rw [Multiset.filter_map] at hm
  have h : s.filter (P ∘ f) = s.filter P := Multiset.filter_congr hP
  exact (congrArg (Multiset.map f) h).symm.trans hm

variable {α ι : Type*} (p : α → Prop) [DecidablePred p]

/-- Summing the multiplicities of the distinct elements satisfying `p` counts, with multiplicity,
the elements satisfying `p`. -/
theorem sum_filter_count_eq_countP [DecidableEq α] (s : Multiset α) :
    ∑ x ∈ s.toFinset with p x, s.count x = s.countP p := by
  induction s using Quot.induction_on
  simpa using Finset.sum_filter_count_eq_countP p _

/-- Filtering distributes over a finite sum of multisets. -/
@[simp]
theorem filter_sum (s : Finset ι) (f : ι → Multiset α) :
    filter p (∑ i ∈ s, f i) = ∑ i ∈ s, filter p (f i) :=
  map_sum (⟨⟨filter p, filter_zero p⟩, filter_add p⟩ : Multiset α →+ Multiset α) f s

/-- If every element of `s` satisfies `P i` for exactly one `i ∈ S`, then `s` is the sum of its
parts `s.filter (P i)` over `i ∈ S`. -/
theorem sum_filter_eq_self {s : Multiset α} {S : Finset ι} {P : ι → α → Prop}
    [∀ i, DecidablePred (P i)] (h : ∀ x ∈ s, ∃! i, i ∈ S ∧ P i x) :
    ∑ i ∈ S, s.filter (P i) = s := by
  classical
  ext x
  simp_rw [count_sum', count_filter]
  by_cases hx : x ∈ s
  · obtain ⟨i, ⟨hi, hix⟩, hu⟩ := h x hx
    rw [Finset.sum_eq_single i (fun j hj hji ↦ ite_eq_right fun hjx ↦ hji (hu j ⟨hj, hjx⟩))
      (fun hi' ↦ (hi' hi).elim), ite_eq_left hix]
  · simp [count_eq_zero.2 hx]

/-- The product of `if p x then a else 1` over a multiset is `a` raised to the number of its
elements satisfying `p`, counted with multiplicity. -/
theorem prod_map_ite_one {M : Type*} [CommMonoid M] (s : Multiset α) (a : M) :
    (s.map fun x ↦ if p x then a else 1).prod = a ^ (s.filter p).card :=
  Quot.inductionOn s fun l ↦ by simp [List.prod_map_ite]

/-- The product of `f` over the elements satisfying `p` is the product over all elements of
`if p x then f x else 1`. -/
@[to_additive /-- The sum of `f` over the elements satisfying `p` is the sum over all elements of
`if p x then f x else 0`. -/]
theorem prod_map_filter {M : Type*} [CommMonoid M] (s : Multiset α) (f : α → M) :
    ((s.filter p).map f).prod = (s.map fun x ↦ if p x then f x else 1).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases h : p a <;> simp [h, ih]

/-- Over a multiset, a function equal to `1` where `g = c` has product equal to the product of its
products over the elements with `g < c` and with `c < g`. -/
@[to_additive /-- Over a multiset, a function vanishing where `g = c` has sum equal to the sum of
its sums over the elements with `g < c` and with `c < g`. -/]
theorem prod_map_eq_filter_lt_mul_filter_lt {α β M : Type*} [LinearOrder β] [CommMonoid M]
    (g : α → β) (c : β) {f : α → M} (hf : ∀ a, g a = c → f a = 1) (s : Multiset α) :
    (s.map f).prod = ((s.filter (g · < c)).map f).prod * ((s.filter (c < g ·)).map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases lt_trichotomy (g a) c with ha | ha | ha
    · simp [ha, ha.not_gt, ih, mul_assoc]
    · simp [ha, hf a ha, ih]
    · simp [ha, ha.not_gt, ih, mul_left_comm]

/-- Filtering a multiset of pairs on the second coordinate `b` and projecting to the first
coordinate counts `a` as often as the pair `(a, b)` occurs. -/
@[simp]
theorem count_map_fst_filter_snd_eq {β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Multiset (α × β)) (a : α) (b : β) :
    ((s.filter (·.2 = b)).map Prod.fst).count a = s.count (a, b) := by
  rw [count_map, filter_filter, count_eq_card_filter_eq]
  congr 1
  refine filter_congr fun x _ ↦ ?_
  rcases x with ⟨x, y⟩
  simp only [Prod.mk.injEq]
  tauto

section Tagged

variable {β : Type*} [Fintype ι] [DecidableEq β] (μ : ι → Multiset α) {g : ι → β}

/-- Tagging the elements of each `μ j` with an injective label `g j`, the pair `(a, g i)` occurs in
the sum as often as `a` occurs in `μ i`. -/
theorem count_sum_map_prodMk_of_injective [DecidableEq α] (hg : Function.Injective g) (a : α)
    (i : ι) :
    (∑ j, (μ j).map fun x ↦ (x, g j)).count (a, g i) = (μ i).count a := by
  rw [count_sum', Finset.sum_eq_single i]
  · exact count_map_eq_count' _ _ (fun x y hxy ↦ (Prod.ext_iff.1 hxy).1) a
  · intro j _ hj
    refine count_eq_zero_of_notMem fun hmem ↦ hj ?_
    obtain ⟨x, _, hx⟩ := mem_map.1 hmem
    exact hg (Prod.ext_iff.1 hx).2
  · simp

/-- Tagging the elements of each `μ j` with the label `g j`, no pair in the sum carries a label
outside the range of `g`. -/
theorem count_sum_map_prodMk_of_notMem_range [DecidableEq α] (a : α) {b : β}
    (hb : b ∉ Set.range g) :
    (∑ j, (μ j).map fun x ↦ (x, g j)).count (a, b) = 0 := by
  rw [count_sum']
  refine Finset.sum_eq_zero fun j _ ↦ count_eq_zero_of_notMem fun hmem ↦ hb ?_
  obtain ⟨x, _, hx⟩ := mem_map.1 hmem
  exact ⟨j, (Prod.ext_iff.1 hx).2⟩

/-- Tagging the elements of each `μ j` with an injective label `g j` and adding them up, the
elements with label `g i` are those of `μ i`. -/
theorem map_fst_filter_sum_map_prodMk (hg : Function.Injective g) (i : ι) :
    ((∑ j, (μ j).map fun x ↦ (x, g j)).filter (·.2 = g i)).map Prod.fst = μ i := by
  classical
  exact ext.2 fun a ↦ by rw [count_map_fst_filter_snd_eq, count_sum_map_prodMk_of_injective μ hg]

end Tagged

end Multiset
