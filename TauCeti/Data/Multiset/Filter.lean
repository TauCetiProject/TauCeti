/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Filter
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.SuccPred.Nat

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
`a` raised to the number of elements satisfying `p`, and multiplying by `a` the factors `f x` with
`p x` multiplies a product by that power (`Multiset.prod_map_ite_mul`). A product over the elements
satisfying `p` is a product over all elements with the others replaced by `1`
(`Multiset.prod_map_filter`), and the product of a function equal to `1` where `g = c` splits
into the products over the elements with `g < c` and with `c < g`
(`Multiset.prod_map_eq_filter_lt_mul_filter_lt`). For a function `d` to `ℕ`, the multiset of the
elements with `j < d x` is the sum of the multisets of the elements with `j + 1 < d x` and with
`d x = j + 1` (`Multiset.filter_lt_eq_filter_succ_lt_add`). Finally,
filtering a multiset of pairs on the second coordinate and projecting to the first recovers the
multiplicities of the pairs
(`Multiset.count_map_fst_filter_snd_eq`). In particular, tagging the elements of a family of
multisets `μ j` with an injective label `g j` and adding them up, the part with label `g i`
recovers `μ i` (`Multiset.map_fst_filter_sum_map_prodMk`).

Summing the multiplicities of the distinct elements satisfying `p` counts the elements satisfying
`p` (`Multiset.sum_filter_count_eq_countP`), the multiset form of Mathlib's
`Finset.sum_filter_count_eq_countP` for lists.

Removing the copies of `a` from a multiset and adding them back recovers it
(`Multiset.filter_ne_add_replicate_count`).

In a linear order, the cardinality splits into the counts above, below, and at a given element
(`Multiset.card_eq_countP_gt_add_countP_lt_add_count`). More generally, cutting at the points
`t 0 < t 1 < ⋯ < t M`, the number of elements between `t 0` and `t M` is the sum of the numbers
of elements in the open intervals `(t k, t (k + 1))` and of the multiplicities of the points
`t k` (`Multiset.countP_Icc_eq_sum_countP_Ioo_add_sum_count`). This is how a count of roots on a
closed interval is assembled from counts on the open intervals of a subdivision and the
multiplicities at its points.

A threshold for a function with values in a linear order splits a multiset into the elements
above it and the others (`Multiset.exists_eq_add_forall_lt_and_forall_le`).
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

/-- Cut at the points `t 0 < t 1 < ⋯ < t M` of a linear order, the elements of a multiset lying
between `t 0` and `t M` are those in the open intervals `(t k, t (k + 1))` for `k < M`, together
with those equal to some `t k` for `k ≤ M`, counted with multiplicity. -/
theorem countP_Icc_eq_sum_countP_Ioo_add_sum_count {α : Type*} [LinearOrder α] (s : Multiset α)
    {t : ℕ → α} {M : ℕ} (ht : ∀ k < M, t k < t (k + 1)) :
    s.countP (fun x ↦ t 0 ≤ x ∧ x ≤ t M) =
      ∑ k ∈ Finset.range M, s.countP (fun x ↦ t k < x ∧ x < t (k + 1)) +
        ∑ k ∈ Finset.range (M + 1), s.count (t k) := by
  induction M with
  | zero =>
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_range_one] at ih ⊢
      simp only [countP_cons, count_cons, ih]
      grind
  | succ M ih =>
    -- Cut `[t 0, t (M + 1)]` into `[t 0, t M]`, `(t M, t (M + 1))` and `{t (M + 1)}`.
    have h0 : t 0 ≤ t M := (strictMonoOn_Iic_of_lt_succ fun k hk ↦ ht k (by omega)).monotoneOn
      (Set.mem_Iic.2 M.zero_le) Set.self_mem_Iic M.zero_le
    have h1 : t M < t (M + 1) := ht M (Nat.lt_succ_self M)
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (M + 1), add_add_add_comm,
      ← ih fun k hk ↦ ht k (by omega)]
    clear ih
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [countP_cons, count_cons, ih]
      grind

/-- A threshold `t` splits a multiset `s` into elements with `t < f a` and elements with
`f a ≤ t`. -/
theorem exists_eq_add_forall_lt_and_forall_le {α β : Type*} [LinearOrder β] (s : Multiset α)
    (f : α → β) (t : β) : ∃ A B, s = A + B ∧ (∀ a ∈ A, t < f a) ∧ ∀ b ∈ B, f b ≤ t :=
  ⟨s.filter (t < f ·), s.filter (¬t < f ·), (filter_add_not _ s).symm,
    fun _ ha ↦ (mem_filter.1 ha).2, fun _ hb ↦ not_lt.1 (mem_filter.1 hb).2⟩

/-- The weak upper cut at `t` and its strict lower complement partition a multiset. -/
theorem exists_eq_add_forall_le_and_forall_lt {α β : Type*} [LinearOrder β] (s : Multiset α)
    (f : α → β) (t : β) : ∃ A B, s = A + B ∧ (∀ a ∈ A, t ≤ f a) ∧ ∀ b ∈ B, f b < t :=
  ⟨s.filter (t ≤ f ·), s.filter (¬t ≤ f ·), (filter_add_not _ s).symm,
    fun _ ha ↦ (mem_filter.1 ha).2, fun _ hb ↦ not_le.1 (mem_filter.1 hb).2⟩

/-- Filtering `A + B` keeps exactly `A` when the predicate holds on `A` and fails on `B`. -/
theorem filter_add_eq_left_of_forall {α : Type*} {A B : Multiset α}
    (P : α → Prop) [DecidablePred P] (hA : ∀ a ∈ A, P a) (hB : ∀ b ∈ B, ¬ P b) :
    (A + B).filter P = A := by
  rw [filter_add, filter_eq_self.2 hA, filter_eq_nil.2 hB, add_zero]

/-- A map that fixes a multiset and preserves a predicate on its members also fixes the
filtered multiset. -/
theorem map_filter_eq_filter_of_map_eq_self {α : Type*} {s : Multiset α} {f : α → α}
    (hs : s.map f = s) (P : α → Prop) [DecidablePred P] (hP : ∀ x ∈ s, P (f x) ↔ P x) :
    (s.filter P).map f = s.filter P := by
  have hm := congrArg (Multiset.filter P) hs
  rw [Multiset.filter_map] at hm
  have h : s.filter (P ∘ f) = s.filter P := Multiset.filter_congr hP
  exact (congrArg (Multiset.map f) h).symm.trans hm

/-- Removing the copies of `a` from a multiset and adding them back recovers it. -/
theorem filter_ne_add_replicate_count {α : Type*} [DecidableEq α] (s : Multiset α) (a : α) :
    s.filter (· ≠ a) + replicate (s.count a) a = s := by
  conv_rhs => rw [← filter_add_not (· ≠ a) s]
  simp [filter_eq']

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

/-- Multiplying by `a` the factors `f x` of the elements satisfying `p` multiplies the product over
a multiset by `a` raised to the number of those elements, counted with multiplicity. -/
theorem prod_map_ite_mul {M : Type*} [CommMonoid M] (s : Multiset α) (f : α → M) (a : M) :
    (s.map fun x ↦ if p x then f x * a else f x).prod =
      (s.map f).prod * a ^ (s.filter p).card := by
  rw [← prod_map_ite_one, ← prod_map_mul]
  simp only [mul_ite, mul_one]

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

/-- For a function `d` to `ℕ`, the elements `x` of a multiset with `j < d x` are the elements with
`j + 1 < d x` together with the elements with `d x = j + 1`, counted with multiplicity. -/
theorem filter_lt_eq_filter_succ_lt_add (s : Multiset α) (d : α → ℕ) (j : ℕ) :
    s.filter (j < d ·) = s.filter (j + 1 < d ·) + s.filter (d · = j + 1) := by
  have hlt : (s.filter (j < d ·)).filter (j + 1 < d ·) = s.filter (j + 1 < d ·) := by
    rw [filter_filter]
    exact filter_congr fun x _ ↦ by omega
  have heq : (s.filter (j < d ·)).filter (¬j + 1 < d ·) = s.filter (d · = j + 1) := by
    rw [filter_filter]
    exact filter_congr fun x _ ↦ by omega
  rw [← hlt, ← heq, filter_add_not]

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

/-- Selecting pairs with first coordinate `a` and retaining their second coordinates
preserves the multiplicity of each pair `(a, b)` as the multiplicity of `b`. -/
@[simp]
theorem count_filterMap_fst_eq_some_snd {β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Multiset (α × β)) (a : α) (b : β) :
    (s.filterMap fun p => if p.1 = a then some p.2 else none).count b = s.count (a, b) := by
  rw [← map_filter_eq_filterMap Prod.snd (·.1 = a)]
  have h := count_map_fst_filter_snd_eq (s.map Prod.swap) b a
  rw [filter_map, map_map] at h
  exact h.trans (count_map_eq_count' Prod.swap s Prod.swap_injective (a, b))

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
