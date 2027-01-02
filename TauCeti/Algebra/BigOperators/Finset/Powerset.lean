/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Algebra.GroupWithZero.Indicator

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sups
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Preorder.Finite

/-!
# Splitting products and sums over the subsets of a finite set

A product (or sum) over all subsets of a finite set `s` with at least two elements splits into four
parts: the empty set, the singletons, the subsets with at least two elements other than `s`, and
`s` itself. This is the bookkeeping behind expansions of the form
`∏_{i ∈ s} (1 + x_i) = ∑_{S ⊆ s} ∏_{i ∈ S} x_i`, where the four parts are the constant term, the
linear terms, the mixed terms, and the top-degree term.

A product over the `n + 1`-element subsets of `insert a s`, with `a ∉ s`, splits into the
product over the `n + 1`-element subsets of `s` and the product over the sets `insert a t` with `t`
an `n`-element subset of `s`. This is the inductive step for elementary symmetric sums.

For `s ⊆ t`, the sets between `s` and `t` are the sets `s ∪ u` for `u ⊆ t \ s`, each obtained once,
so a product over the interval `[s, t]` is a product over the subsets of `t \ s`.

A pair of an `n`-element subset `t` of `s` and an element `a ∈ s \ t` is the same as a pair of an
`n + 1`-element subset `u` of `s` and an element `a ∈ u`, with `t = u.erase a`. This reindexes a
double product or sum over such pairs.

For a family commuting pairwise only on `s`, a sum of noncommutative products over the
`n`-element subsets of `u ⊆ s` can be rewritten with the family extended by zero outside `s`,
which commutes pairwise everywhere.

Over a commutative ring without zero divisors in which `2 ≠ 0`, the sign characters
`S ↦ (-1)^|S ∩ Q|` on the subsets of a finite set `J` are linearly independent.

For an integer function `g` positive on a finite set `X`, a subset of `X` has at most as many
elements as its total `g`. So only the empty subset has total `0`, the subsets of total `1` are the
singletons of the points where `g` equals `1`, and the subsets of total `2` are the singletons of
the points where `g` equals `2` and the pairs of points where `g` equals `1`. This evaluates sums
over the subsets of a fixed small total.

## Main results

* `Finset.prod_powerset_eq_singleton_mul_prod_pair`,
  `Finset.sum_powerset_eq_singleton_add_sum_pair`: a product or sum supported on singletons
  and pairs containing a fixed element.

* `TauCeti.eq_zero_of_sum_powerset_neg_one_pow_card_inter`: the sign characters
  `S ↦ (-1)^|S ∩ Q|` separate the subsets of a finite set when `2 ≠ 0`.
* `TauCeti.prod_powerset_eq_mul_prod_singleton_mul_prod_filter_mul`,
  `TauCeti.sum_powerset_eq_add_sum_singleton_add_sum_filter_add`: the four-part splitting.
* `Finset.prod_powersetCard_one`, `Finset.sum_powersetCard_one`: a product or sum over the
  one-element subsets of `s` is the product or sum over the singletons of elements of `s`.
* `Finset.prod_powerset_union`, `Finset.sum_powerset_union`: a product or sum over the subsets of a
  disjoint union as a double product or sum over the subsets of its two parts.
* `Finset.prod_powersetCard_succ_insert`, `Finset.sum_powersetCard_succ_insert`: splitting over
  the `n + 1`-element subsets of `insert a s`.
* `Finset.prod_powersetCard_two`, `Finset.sum_powersetCard_two`: a product or sum over the
  two-element subsets of `s`, in a linear order, as one over the pairs `p < q` in `s`.
* `Finset.prod_Icc_eq_prod_powerset_sdiff`, `Finset.sum_Icc_eq_sum_powerset_sdiff`: a product or
  sum over the interval `[s, t]` as one over the subsets of `t \ s`.
* `Finset.sum_powerset_insert_neg_one_pow_smul`: a signed sum over the subsets of `insert a s` as a
  signed sum of the differences `f (insert a t) - f t` over the subsets of `s`; with ring
  multiplication in place of integer scalars, `Finset.sum_powerset_insert_neg_one_pow_mul`.
* `Finset.prod_powersetCard_prod`, `Finset.sum_powersetCard_sum`: double counting, each element
  lying in `(#s - 1).choose (n - 1)` of the `n`-element subsets.
* `Finset.prod_powersetCard_prod_sdiff`, `Finset.sum_powersetCard_sum_sdiff`: reindexing the pairs
  of an `n`-element subset `t` and an element of `s \ t` by the `n + 1`-element subsets and their
  elements.
* `Finset.prod_powersetCard_prod_powersetCard_sdiff`,
  `Finset.sum_powersetCard_sum_powersetCard_sdiff`: double counting the pairs of disjoint subsets
  with `m` and `n` elements.
* `Finset.sum_noncommProd_powersetCard_eq_indicator`: sums of noncommutative products over
  `n`-element subsets, rewritten with the family extended by zero.
* `Finset.sum_noncommProd_powersetCard_succ_insert`: the recursion for the sum of the products
  over the `n + 1`-element subsets when an index is added to `s`, and
  `Finset.sum_noncommProd_powersetCard_succ_insert_of_pairwise_commute`, the same recursion as
  sums over `powersetCard` for a family commuting pairwise everywhere.
* `Finset.sum_powerset_filter_card`: a sum over the subsets of `s` with cardinality in a given set,
  of a function of the cardinality, grouped by cardinality.
* `Finset.sum_powerset_card`: the sum of the cardinalities of all subsets of `s` equals
  `#s * 2 ^ (#s - 1)`.
* `Finset.sum_powerset_ite_sum_eq_zero`, `Finset.sum_powerset_ite_sum_eq_one`,
  `Finset.sum_powerset_ite_sum_eq_two`: sums over the subsets on which a positive integer function
  has total `0`, `1` and `2`.
* `Finset.sum_powerset_sum_powerset_ite_eq_two`: sums over the pairs of subsets of two sets whose
  totals add up to `2`.
* `Finset.prod_powerset_eq_mul_prod_insert_max`, `Finset.sum_powerset_eq_add_sum_insert_max`:
  splitting a product or sum over `u.powerset` in a linear order into `∅` and nonempty subsets
  grouped by their maximum element.
* `Finset.exists_sum_eq_zero_and_forall_sum_sdiff_ne_zero`: removing a vanishing subsum can
  leave a subsum with the same total and with no nonempty vanishing subsum.
* `Finset.exists_minimal_nonempty_subsum_eq`: a sum over a nonempty finset has an
  inclusion-minimal nonempty subsum with the same total, including when the total is zero.
* `TauCeti.exists_minimal_subprod_eq_one`, `TauCeti.exists_minimal_vanishing_subsum`: a trivial
  product with a nontrivial factor has a minimal trivial subproduct with at least two factors, and
  likewise for sums.
-/

public section

open scoped Function

namespace Finset

variable {α β : Type*} [CommMonoid β]

/-- A product over subsets of `s` that is one on sets not containing `i` and on sets of more
than two elements is the singleton factor times the pair factors containing `i`.

Adapted from `sum_finset_eq_singleton_add_sum_pair` in B. Braams's `lean-MSSS`,
`MSSS/Lattice/MarkovField.lean` (<https://github.com/bjbraams/lean-MSSS>). -/
@[to_additive /-- A sum over subsets of `s` that vanishes
on sets not containing `i` and on sets of more than two elements is the singleton term plus
the pair terms containing `i`.

Adapted from `sum_finset_eq_singleton_add_sum_pair` in B. Braams's `lean-MSSS`,
`MSSS/Lattice/MarkovField.lean` (<https://github.com/bjbraams/lean-MSSS>). -/]
theorem prod_powerset_eq_singleton_mul_prod_pair [DecidableEq α]
    (s : Finset α) (f : Finset α → β) {i : α} (hi : i ∈ s)
    (hz : ∀ T ⊆ s, i ∉ T ∨ 2 < T.card → f T = 1) :
    ∏ T ∈ s.powerset, f T = f {i} * ∏ j ∈ s.erase i, f {i, j} := by
  have hinj : Set.InjOn (fun j ↦ ({i, j} : Finset α)) ((s.erase i : Finset α) : Set α) := by
    intro a ha b _ hab
    have hm : a ∈ ({i, b} : Finset α) := by
      rw [← show ({i, a} : Finset α) = {i, b} from hab]
      simp
    simpa [ne_of_mem_erase ha] using hm
  have hsingle : ({i} : Finset α) ∉ (s.erase i).image fun j ↦ ({i, j} : Finset α) := by
    simp only [mem_image, not_exists, not_and]
    intro j hj heq
    have := card_pair (ne_of_mem_erase hj).symm
    rw [heq, card_singleton] at this
    exact absurd this (by norm_num)
  rw [← prod_image hinj, ← prod_insert hsingle]
  have hsub : insert {i} ((s.erase i).image fun j ↦ ({i, j} : Finset α)) ⊆ s.powerset := by
    intro T hT
    rcases mem_insert.1 hT with rfl | hT
    · exact mem_powerset.2 (singleton_subset_iff.2 hi)
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hT
      exact mem_powerset.2 (insert_subset hi (singleton_subset_iff.2 (mem_of_mem_erase hj)))
  refine (prod_subset hsub fun T hTs ht ↦ hz T (mem_powerset.1 hTs) ?_).symm
  by_contra! h
  obtain ⟨hiT, hT2⟩ := h
  rcases Nat.lt_or_ge T.card 2 with h1 | h2
  · have h1 : T.card = 1 := le_antisymm (by omega) (card_pos.2 ⟨i, hiT⟩)
    obtain ⟨k, rfl⟩ := card_eq_one.1 h1
    exact ht (by simp [mem_singleton.1 hiT])
  · obtain ⟨j, hj⟩ := card_eq_one.1 (show (T.erase i).card = 1 by
      rw [card_erase_of_mem hiT]; omega)
    have hji : j ≠ i := ne_of_mem_erase (hj ▸ mem_singleton_self j)
    have hjs : j ∈ s := (mem_powerset.1 hTs)
      (mem_of_mem_erase (hj ▸ mem_singleton_self j))
    refine ht (mem_insert_of_mem (mem_image.2 ⟨j, mem_erase.2 ⟨hji, hjs⟩, ?_⟩))
    rw [← hj, insert_erase hiT]

/-- A product over the one-element subsets of `s` is the product over the singletons `{i}` of
the elements `i ∈ s`. -/
@[to_additive sum_powersetCard_one /-- A sum over the one-element subsets of `s` is the sum over
the singletons `{i}` of the elements `i ∈ s`. -/]
theorem prod_powersetCard_one (s : Finset α) (f : Finset α → β) :
    ∏ t ∈ s.powersetCard 1, f t = ∏ i ∈ s, f {i} := by
  simp [powersetCard_one]

/-- A product over the subsets of a disjoint union `s ∪ t` is the double product over the subsets
of `s` and of `t`.

Generalizes `sum_powerset_union_image_add` in `EnumerativeCombinatorics/Poset/Join.lean` of
`AxiomMath/EnumerativeCombinatorics` (Apache-2.0, author Colin Defant), commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. -/
@[to_additive /-- A sum over the subsets of a disjoint union `s ∪ t` is the double sum over the
subsets of `s` and of `t`.

Generalizes `sum_powerset_union_image_add` in `EnumerativeCombinatorics/Poset/Join.lean` of
`AxiomMath/EnumerativeCombinatorics` (Apache-2.0, author Colin Defant), commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. -/]
theorem prod_powerset_union [DecidableEq α] {s t : Finset α} (h : Disjoint s t)
    (f : Finset α → β) :
    ∏ u ∈ (s ∪ t).powerset, f u = ∏ u ∈ s.powerset, ∏ v ∈ t.powerset, f (u ∪ v) := by
  have hinj : Set.InjOn (fun x : Finset α × Finset α => x.1 ⊔ x.2)
      (s.powerset ×ˢ t.powerset : Set (Finset α × Finset α)) := by
    rw [← card_sups_iff, ← powerset_union, card_powerset, card_union_of_disjoint h, pow_add,
      card_powerset, card_powerset]
  rw [powerset_union, ← image_sup_product, prod_image (by rwa [coe_product]), prod_product]
  rfl

/-- A product over the `n + 1`-element subsets of `insert a s`, with `a ∉ s`, is the product over
the `n + 1`-element subsets of `s` times the product over the sets `insert a t` with `t` an
`n`-element subset of `s`. -/
@[to_additive /-- A sum over the `n + 1`-element subsets of `insert a s`, with `a ∉ s`, is the sum
over the `n + 1`-element subsets of `s` plus the sum over the sets `insert a t` with `t` an
`n`-element subset of `s`. -/]
theorem prod_powersetCard_succ_insert [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s)
    (n : ℕ) (f : Finset α → β) :
    ∏ t ∈ (insert a s).powersetCard (n + 1), f t =
      (∏ t ∈ s.powersetCard (n + 1), f t) * ∏ t ∈ s.powersetCard n, f (insert a t) := by
  rw [powersetCard_succ_insert ha, prod_union, prod_image]
  · exact insert_erase_invOn.2.injOn.mono fun t ht ↦
      notMem_mono (mem_powersetCard.1 ht).1 ha
  · aesop (add simp [disjoint_left, insert_subset_iff, mem_powersetCard])

/-- In a linear order, a product over the two-element subsets `{p, q}` of `s` is the iterated
product over `q` and over the `p < q`. -/
@[to_additive /-- In a linear order, a sum over the two-element subsets `{p, q}` of `s` is the
iterated sum over `q` and over the `p < q`. -/]
theorem prod_powersetCard_two [LinearOrder α] (s : Finset α) (f : Finset α → β) :
    ∏ t ∈ s.powersetCard 2, f t = ∏ q ∈ s, ∏ p ∈ s with p < q, f {p, q} := by
  induction s using Finset.induction_on_max with
  | empty => rw [powersetCard_eq_empty.2 (by simp), prod_empty, prod_empty]
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ (ha a h).false
    have h : ∏ q ∈ s, ∏ p ∈ insert a s with p < q, f {p, q} =
        ∏ q ∈ s, ∏ p ∈ s with p < q, f {p, q} :=
      prod_congr rfl fun q hq ↦ by simp [filter_insert, (ha q hq).not_gt]
    rw [prod_powersetCard_succ_insert has, prod_powersetCard_one, prod_insert has, h, ih, mul_comm]
    simp [filter_insert, filter_true_of_mem ha, pair_comm]

/-- For `s ⊆ t`, the interval `[s, t]` is the image of the subsets of `t \ s` under the injection
`u ↦ s ∪ u`, so a product over `[s, t]` is a product over these subsets. -/
@[to_additive /-- For `s ⊆ t`, the interval `[s, t]` is the image of the subsets of `t \ s` under
the injection `u ↦ s ∪ u`, so a sum over `[s, t]` is a sum over these subsets. -/]
theorem prod_Icc_eq_prod_powerset_sdiff [DecidableEq α] {s t : Finset α} (h : s ⊆ t)
    (f : Finset α → β) : ∏ u ∈ Icc s t, f u = ∏ u ∈ (t \ s).powerset, f (s ∪ u) := by
  rw [Icc_eq_image_powerset h, prod_image fun u hu v hv huv =>
    (union_left_inj (disjoint_sdiff.mono_right (mem_powerset.1 hu))
      (disjoint_sdiff.mono_right (mem_powerset.1 hv))).1 (by rwa [union_comm u, union_comm v])]

/-- **A signed sum over the subsets of `insert a s` is a signed sum of differences.** For `a ∉ s`,
the sets `t ∌ a` and `insert a t` pair up: `∑_{t ⊆ insert a s} (-1)^{|insert a s| - |t|} f t`
is `∑_{t ⊆ s} (-1)^{|s| - |t|} (f (insert a t) - f t)`.
The signs act by integer scalar multiplication on an additive commutative group. This is one
step of the Möbius transform on the Boolean lattice.

Adapted from the local `hsplit` proof in `canonicalPotential_eq_zero_of_not_isClique` in
`MSSS/Lattice/MarkovField.lean` of B. Braams's `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), generalized to additive commutative groups. -/
theorem sum_powerset_insert_neg_one_pow_smul {M : Type*} [AddCommGroup M] [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (f : Finset α → M) :
    ∑ t ∈ (insert a s).powerset, (-1 : ℤ) ^ (#(insert a s) - #t) • f t =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ (#s - #t) • (f (insert a t) - f t) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun t ht ↦ ?_
  have hat : a ∉ t := fun h ↦ ha (mem_powerset.1 ht h)
  have hts := card_le_card (mem_powerset.1 ht)
  have hexp : #s + 1 - #t = #s - #t + 1 := by omega
  rw [card_insert_of_notMem ha, card_insert_of_notMem hat, Nat.add_sub_add_right, hexp]
  simp only [pow_succ, mul_neg_one, neg_zsmul, zsmul_sub, neg_add_eq_sub]

/-- `Finset.sum_powerset_insert_neg_one_pow_smul` with the signs multiplying ring elements:
for `a ∉ s`, `∑_{t ⊆ insert a s} (-1)^{|insert a s| - |t|} f t` is
`∑_{t ⊆ s} (-1)^{|s| - |t|} (f (insert a t) - f t)`. -/
theorem sum_powerset_insert_neg_one_pow_mul {R : Type*} [Ring R] [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) (f : Finset α → R) :
    ∑ t ∈ (insert a s).powerset, (-1 : R) ^ (#(insert a s) - #t) * f t =
      ∑ t ∈ s.powerset, (-1 : R) ^ (#s - #t) * (f (insert a t) - f t) := by
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    sum_powerset_insert_neg_one_pow_smul ha f

/-- **Double counting over the `n`-element subsets**: for `0 < n`, each element of `s` lies in
`(#s - 1).choose (n - 1)` of the `n`-element subsets of `s`, so the product over these subsets of
the products over their elements is `(∏ i ∈ s, f i) ^ (#s - 1).choose (n - 1)`. -/
@[to_additive /-- **Double counting over the `n`-element subsets**: for `0 < n`, each element of
`s` lies in `(#s - 1).choose (n - 1)` of the `n`-element subsets of `s`, so the sum over these
subsets of the sums over their elements is `(#s - 1).choose (n - 1) • ∑ i ∈ s, f i`. -/]
theorem prod_powersetCard_prod {n : ℕ} (hn : 0 < n) (s : Finset α) (f : α → β) :
    ∏ t ∈ s.powersetCard n, ∏ i ∈ t, f i = (∏ i ∈ s, f i) ^ (#s - 1).choose (n - 1) := by
  classical
  rw [prod_comm' (t' := s) (s' := fun i ↦ (s.powersetCard n).filter ({i} ⊆ ·)), ← prod_pow]
  · refine prod_congr rfl fun i hi ↦ ?_
    rw [prod_const, card_filter_powersetCard_subset {i} s n (singleton_subset_iff.2 hi)
      (by simpa using Nat.one_le_iff_ne_zero.2 hn.ne'), card_singleton]
  · intro t i
    simp only [mem_filter, mem_powersetCard, singleton_subset_iff]
    exact ⟨fun h ↦ ⟨h, h.1.1 h.2⟩, fun h ↦ h.1⟩

/-- A product over the `n`-element subsets `t` of `s` and the elements `a ∈ s \ t` is the product
over the `n + 1`-element subsets `u` of `s` and the elements `a ∈ u`, with `t = u.erase a`. -/
@[to_additive /-- A sum over the `n`-element subsets `t` of `s` and the elements `a ∈ s \ t` is the
sum over the `n + 1`-element subsets `u` of `s` and the elements `a ∈ u`, with
`t = u.erase a`. -/]
theorem prod_powersetCard_prod_sdiff [DecidableEq α] (s : Finset α) (n : ℕ)
    (f : α → Finset α → β) :
    ∏ t ∈ s.powersetCard n, ∏ a ∈ s \ t, f a t =
      ∏ u ∈ s.powersetCard (n + 1), ∏ a ∈ u, f a (u.erase a) := by
  rw [prod_sigma', prod_sigma']
  refine prod_nbij' (fun p ↦ ⟨insert p.2 p.1, p.2⟩) (fun p ↦ ⟨p.1.erase p.2, p.2⟩)
      ?_ ?_ ?_ ?_ ?_ <;>
    rintro ⟨t, a⟩ h <;> simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
  · exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
      mem_insert_self _ _⟩
  · exact ⟨⟨(erase_subset _ _).trans h.1.1, by
      rw [card_erase_of_mem h.2, h.1.2, Nat.add_sub_cancel]⟩, h.1.1 h.2, notMem_erase _ _⟩
  · rw [erase_insert h.2.2]
  · rw [insert_erase h.2]
  · rw [erase_insert h.2.2]

/-- **Double counting over disjoint pairs of subsets**: each `n`-element subset `t` of `s` is
disjoint from `(#s - n).choose m` of the `m`-element subsets `u` of `s`, so the product over `u` of
the products over the `n`-element subsets of `s \ u` is
`(∏ t ∈ s.powersetCard n, f t) ^ (#s - n).choose m`. -/
@[to_additive /-- **Double counting over disjoint pairs of subsets**: each `n`-element subset `t` of
`s` is disjoint from `(#s - n).choose m` of the `m`-element subsets `u` of `s`, so the sum over `u`
of the sums over the `n`-element subsets of `s \ u` is
`(#s - n).choose m • ∑ t ∈ s.powersetCard n, f t`. -/]
theorem prod_powersetCard_prod_powersetCard_sdiff [DecidableEq α] (s : Finset α) (m n : ℕ)
    (f : Finset α → β) :
    ∏ u ∈ s.powersetCard m, ∏ t ∈ (s \ u).powersetCard n, f t =
      (∏ t ∈ s.powersetCard n, f t) ^ (#s - n).choose m := by
  rw [prod_comm' (t' := s.powersetCard n) (s' := fun t ↦ (s \ t).powersetCard m), ← prod_pow]
  · refine prod_congr rfl fun t ht ↦ ?_
    obtain ⟨hts, rfl⟩ := mem_powersetCard.1 ht
    rw [prod_const, card_powersetCard, card_sdiff_of_subset hts]
  · intro u t
    simp only [mem_powersetCard, subset_sdiff, disjoint_comm (a := t)]
    tauto

/-- For `u ⊆ s` and a family commuting pairwise on `s`, the sum of the products over the
`n`-element subsets of `u` is the corresponding sum for the family extended by zero outside `s`. -/
theorem sum_noncommProd_powersetCard_eq_indicator {ι R : Type*} [Semiring R] {s u : Finset ι}
    (hu : u ⊆ s) (x : ι → R) (hc : (s : Set ι).Pairwise (Commute on x)) (n : ℕ) :
    ∑ t : u.powersetCard n,
        t.val.noncommProd x (hc.mono (coe_subset.2 ((mem_powersetCard.1 t.property).1.trans hu))) =
      ∑ t ∈ u.powersetCard n,
        t.noncommProd ((s : Set ι).indicator x) (hc.pairwise_commute_indicator.set_pairwise _) := by
  rw [← sum_coe_sort (u.powersetCard n)]
  exact sum_congr rfl fun (t : u.powersetCard n) _ ↦ noncommProd_congr rfl (fun i hi ↦
    (Set.indicator_of_mem (mem_coe.2 ((mem_powersetCard.1 t.property).1.trans hu hi)) x).symm) _

/-- With `a ∉ s`, the sum of the products over the `n + 1`-element subsets of `insert a s` of a
family commuting pairwise everywhere is the corresponding sum over `s` plus `x a` times the sum of
the products over the `n`-element subsets of `s`. -/
theorem sum_noncommProd_powersetCard_succ_insert_of_pairwise_commute {ι R : Type*} [Semiring R]
    [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → R) (hc : Pairwise (Commute on x))
    (n : ℕ) :
    ∑ t ∈ (insert a s).powersetCard (n + 1), t.noncommProd x (hc.set_pairwise _) =
      ∑ t ∈ s.powersetCard (n + 1), t.noncommProd x (hc.set_pairwise _) +
        x a * ∑ t ∈ s.powersetCard n, t.noncommProd x (hc.set_pairwise _) := by
  rw [sum_powersetCard_succ_insert ha, mul_sum]
  exact congrArg _ (sum_congr rfl fun t ht ↦
    noncommProd_insert_of_notMem _ _ _ _ fun h ↦ ha ((mem_powersetCard.1 ht).1 h))

/-- With `a ∉ s`, the sum of the products over the `n + 1`-element subsets of `insert a s` of a
family commuting pairwise on `insert a s` is the corresponding sum over `s` plus `x a` times the
sum of the products over the `n`-element subsets of `s`. -/
theorem sum_noncommProd_powersetCard_succ_insert {ι R : Type*} [Semiring R] [DecidableEq ι]
    {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → R)
    (hc : ((insert a s : Finset ι) : Set ι).Pairwise (Commute on x)) (n : ℕ) :
    ∑ t : (insert a s).powersetCard (n + 1),
        t.val.noncommProd x (hc.mono (coe_subset.2 (mem_powersetCard.1 t.property).1)) =
      ∑ t : s.powersetCard (n + 1), t.val.noncommProd x
          (hc.mono (coe_subset.2 ((mem_powersetCard.1 t.property).1.trans (subset_insert a s)))) +
        x a * ∑ t : s.powersetCard n, t.val.noncommProd x
          (hc.mono (coe_subset.2 ((mem_powersetCard.1 t.property).1.trans (subset_insert a s))))
              := by
  rw [sum_noncommProd_powersetCard_eq_indicator subset_rfl x hc,
    sum_noncommProd_powersetCard_eq_indicator (subset_insert a s) x hc,
    sum_noncommProd_powersetCard_eq_indicator (subset_insert a s) x hc,
    ← Set.indicator_of_mem (mem_coe.2 (mem_insert_self a s)) x]
  exact sum_noncommProd_powersetCard_succ_insert_of_pairwise_commute ha _
    hc.pairwise_commute_indicator n

/-- A sum over the subsets of `s` whose cardinality satisfies `p`, of a function of the
cardinality, grouped by cardinality. -/
theorem sum_powerset_filter_card {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (p : ℕ → Prop)
    [DecidablePred p] (g : ℕ → M) :
    ∑ I ∈ s.powerset with p #I, g #I = ∑ m ∈ range (#s + 1) with p m, (#s).choose m • g m := by
  rw [sum_filter, sum_powerset_apply_card fun m ↦ if p m then g m else 0, sum_filter]
  simp_rw [smul_ite, nsmul_zero]

/-- The sum of the cardinalities of all subsets of a finite set `s` equals `#s * 2 ^ (#s - 1)`. -/
theorem sum_powerset_card {ι : Type*} (s : Finset ι) :
    ∑ t ∈ s.powerset, #t = #s * 2 ^ (#s - 1) := by
  rw [sum_powerset_apply_card (fun n ↦ n)]
  simp_rw [smul_eq_mul, mul_comm ((#s).choose _)]
  exact Nat.sum_range_mul_choose #s

/-- Splitting a product over `u.powerset` in a linear order into `s = ∅` and nonempty subsets
grouped by their maximum element `j ∈ u`. -/
@[to_additive
  /-- Splitting a sum over `u.powerset` in a linear order into `s = ∅` and nonempty subsets
  grouped by their maximum element `j ∈ u`. -/]
theorem prod_powerset_eq_mul_prod_insert_max [LinearOrder α] (u : Finset α)
    (f : Finset α → β) :
    ∏ s ∈ u.powerset, f s =
      f ∅ * ∏ j ∈ u, ∏ t ∈ (u.filter (· < j)).powerset, f (insert j t) := by
  rw [← mul_prod_erase _ _ (empty_mem_powerset u), prod_sigma']
  congr 1; symm
  refine prod_bij (fun p _ ↦ insert p.fst p.snd) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hj, ht⟩ := mem_sigma.mp hp
    refine mem_erase.mpr ⟨(insert_nonempty _ _).ne_empty, mem_powerset.mpr (insert_subset hj ?_)⟩
    exact (mem_powerset.mp ht).trans (filter_subset _ u)
  · have hlt {p : Σ _ : α, Finset α}
        (hp : p ∈ u.sigma fun j ↦ (u.filter (· < j)).powerset) {x : α} (hx : x ∈ p.snd) :
        x < p.fst := by
      simp only [mem_sigma, mem_powerset, subset_iff, mem_filter] at hp
      exact (hp.2 hx).2
    have hmax {p : Σ _ : α, Finset α}
        (hp : p ∈ u.sigma fun j ↦ (u.filter (· < j)).powerset) :
        (insert p.fst p.snd).max' (insert_nonempty _ _) = p.fst :=
      le_antisymm (max'_le _ _ _ fun x hx ↦
        (mem_insert.mp hx).elim (· ▸ le_rfl) fun hx' ↦ (hlt hp hx').le)
        (le_max' _ _ (mem_insert_self _ _))
    have hfst : p₁.fst = p₂.fst := by
      rw [← hmax hp₁, ← hmax hp₂]
      simp only [heq]
    cases p₁ with | mk j₁ t₁ => cases p₂ with | mk j₂ t₂ =>
    simp only at hfst; subst hfst; congr 1
    have herase := congrArg (·.erase j₁) heq
    rwa [erase_insert fun h ↦ lt_irrefl j₁ (hlt hp₁ h),
      erase_insert fun h ↦ lt_irrefl j₁ (hlt hp₂ h)] at herase
  · obtain ⟨hne, hsu⟩ := mem_erase.mp hs
    have hne' : s.Nonempty := ne_empty_iff_nonempty.mp hne
    let j : α := s.max' hne'
    refine ⟨⟨j, s.erase j⟩, mem_sigma.mpr
      ⟨mem_powerset.mp hsu (max'_mem s hne'), mem_powerset.mpr fun x hx ↦ ?_⟩,
      insert_erase (max'_mem s hne')⟩
    obtain ⟨hxj, hxs⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨mem_powerset.mp hsu hxs, lt_of_le_of_ne (le_max' s x hxs) hxj⟩

/-- A finite product can be split into a trivial subproduct and a complementary subproduct
having no nonempty trivial subproduct. The complementary subproduct has the original total. -/
@[to_additive /-- A finite sum can be split into a vanishing subsum and a complementary subsum
having no nonempty vanishing subsum. The complementary subsum has the original total. -/]
theorem exists_prod_eq_one_and_forall_prod_sdiff_ne_one [DecidableEq α] (s : Finset α) (f : α → β) :
    ∃ I ⊆ s, (∏ i ∈ I, f i) = 1 ∧ ∀ J ⊆ s \ I, J.Nonempty → ∏ i ∈ J, f i ≠ 1 := by
  classical
  let candidates := s.powerset.filter fun I ↦ ∏ i ∈ I, f i = 1
  obtain ⟨I, hI⟩ := candidates.exists_maximal ⟨∅, by simp [candidates]⟩
  have ⟨hIs, hI1⟩ : I ⊆ s ∧ ∏ i ∈ I, f i = 1 := by simpa [candidates] using hI.prop
  refine ⟨I, hIs, hI1, fun J hJ hne hJ1 ↦ ?_⟩
  obtain ⟨hJs, hdisj⟩ := subset_sdiff.mp hJ
  have hunion : I ∪ J ∈ candidates := by
    simp [candidates, union_subset hIs hJs, prod_union hdisj.symm, hI1, hJ1]
  have hJI : J ⊆ I := subset_union_right.trans (hI.le_of_ge hunion subset_union_left)
  obtain ⟨j, hj⟩ := hne
  exact disjoint_left.mp hdisj hj (hJI hj)

/-- A nonempty finite product has an inclusion-minimal nonempty subproduct with the same total. -/
@[to_additive exists_minimal_nonempty_subsum_eq /-- A nonempty finite sum has an inclusion-minimal
nonempty subsum with the same total. In particular, a nonempty vanishing sum has a minimal
nonempty vanishing subsum. -/]
theorem exists_minimal_nonempty_subprod_eq {s : Finset α} (hs : s.Nonempty) (f : α → β) :
    ∃ I ⊆ s, I.Nonempty ∧ (∏ i ∈ I, f i) = ∏ i ∈ s, f i ∧
      ∀ J ⊂ I, J.Nonempty → (∏ i ∈ J, f i) ≠ ∏ i ∈ s, f i := by
  classical
  let candidates := s.powerset.filter fun I ↦ I.Nonempty ∧ (∏ i ∈ I, f i) = ∏ i ∈ s, f i
  obtain ⟨I, hI⟩ := candidates.exists_minimal ⟨s, by simp [candidates, hs]⟩
  have ⟨hIs, hne, hprod⟩ : I ⊆ s ∧ I.Nonempty ∧ (∏ i ∈ I, f i) = ∏ i ∈ s, f i := by
    simpa [candidates] using hI.prop
  refine ⟨I, hIs, hne, hprod, fun J hJI hJ hprodJ ↦ hJI.not_ge (hI.le_of_le ?_ hJI.le)⟩
  simp [candidates, hJI.le.trans hIs, hJ, hprodJ]

section SmallSum

variable {ι κ N : Type*} [AddCommMonoid N] {X : Finset ι} {g : ι → ℤ}

/-- A subset of `X`, on which `g` is positive, has at most as many elements as its total `g`. -/
private theorem card_le_sum_of_subset (hX : ∀ a ∈ X, 0 < g a) {M : Finset ι} (hM : M ⊆ X) :
    (#M : ℤ) ≤ ∑ a ∈ M, g a := by
  simpa using card_nsmul_le_sum M g 1 fun a ha => hX a (hM ha)

/-- If `g` is positive on `X`, the sum of `f M` over the subsets `M ⊆ X` with total `g` equal to
`0` is `f ∅`: the only such subset is the empty one. -/
theorem sum_powerset_ite_sum_eq_zero (hX : ∀ a ∈ X, 0 < g a) (f : Finset ι → N) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 0 then f M else 0) = f ∅ := by
  rw [← sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 0) = {∅} := by
    ext M
    simp only [mem_filter, mem_powerset, mem_singleton]
    refine ⟨fun ⟨hM, hsum⟩ => card_eq_zero.mp ?_, fun h => h ▸ ⟨empty_subset _, by simp⟩⟩
    have := card_le_sum_of_subset hX hM
    rw [hsum] at this
    omega
  simp [this]

/-- A subset of `X` with fewer than two elements and nonzero total `g` equal to `j` is a one-element
subset of the points of `X` where `g` equals `j`. -/
private theorem mem_powersetCard_one_filter_of_card_lt_two {j : ℤ} (hj : j ≠ 0) {M : Finset ι}
    (hM : M ⊆ X) (hsum : ∑ a ∈ M, g a = j) (hcard : #M < 2) :
    M ∈ (X.filter (g · = j)).powersetCard 1 := by
  have hne : M.Nonempty := nonempty_of_sum_ne_zero (by rw [hsum]; exact hj)
  have hone : #M = 1 := by
    have := card_pos.mpr hne
    omega
  obtain ⟨a, rfl⟩ := card_eq_one.mp hone
  exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr <|
    mem_filter.mpr ⟨singleton_subset_iff.mp hM, by simpa using hsum⟩, hone⟩

/-- An `n`-element subset of the points of `X` where `g` equals `j` is a subset of `X` with total
`g` equal to `n * j`. -/
private theorem subset_and_sum_eq_of_mem_powersetCard_filter {j : ℤ} {n : ℕ} {M : Finset ι}
    (h : M ∈ (X.filter (g · = j)).powersetCard n) : M ⊆ X ∧ ∑ a ∈ M, g a = n * j := by
  obtain ⟨hM, hcard⟩ := mem_powersetCard.mp h
  refine ⟨hM.trans (filter_subset _ _), ?_⟩
  rw [sum_congr rfl fun a ha => (mem_filter.mp (hM ha)).2]
  simp [hcard]

/-- If `g` is positive on `X`, the sum of `f M` over the subsets `M ⊆ X` with total `g` equal to
`1` is the sum of `f {a}` over the points `a ∈ X` where `g` equals `1`: these subsets are the
singletons of those points. -/
theorem sum_powerset_ite_sum_eq_one (hX : ∀ a ∈ X, 0 < g a) (f : Finset ι → N) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 1 then f M else 0) = ∑ a ∈ X with g a = 1, f {a} := by
  rw [← sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 1) =
      (X.filter (g · = 1)).powersetCard 1 := by
    ext M
    rw [mem_filter, mem_powerset]
    refine ⟨fun ⟨hM, hsum⟩ => ?_, fun h => by
      simpa using subset_and_sum_eq_of_mem_powersetCard_filter h⟩
    have := card_le_sum_of_subset hX hM
    exact mem_powersetCard_one_filter_of_card_lt_two one_ne_zero hM hsum (by omega)
  rw [this, sum_powersetCard_one]

/-- If `g` is positive on `X`, the sum of `f M` over the subsets `M ⊆ X` with total `g` equal to
`2` is the sum of `f {a}` over the points `a ∈ X` where `g` equals `2` plus the sum of `f M` over
the two-element sets `M` of points where `g` equals `1`: these are the subsets of total `2`. -/
theorem sum_powerset_ite_sum_eq_two (hX : ∀ a ∈ X, 0 < g a) (f : Finset ι → N) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 2 then f M else 0) =
      ∑ a ∈ X with g a = 2, f {a} + ∑ M ∈ (X.filter (g · = 1)).powersetCard 2, f M := by
  classical
  rw [← sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 2) =
      (X.filter (g · = 2)).powersetCard 1 ∪ (X.filter (g · = 1)).powersetCard 2 := by
    ext M
    rw [mem_union, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hM, hsum⟩
      rcases Nat.lt_or_ge #M 2 with h | h
      · exact Or.inl (mem_powersetCard_one_filter_of_card_lt_two two_ne_zero hM hsum h)
      · have := card_le_sum_of_subset hX hM
        obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a ≠ b ∧ M = {a, b} := card_eq_two.mp (by omega)
        have ha := hX a (hM (by simp))
        have hb := hX b (hM (by simp))
        rw [sum_pair hab] at hsum
        refine Or.inr (mem_powersetCard.mpr ⟨fun c hc => ?_, card_pair hab⟩)
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact mem_filter.mpr ⟨hM (by simp), by omega⟩
        · exact mem_filter.mpr ⟨hM (by simp), by omega⟩
    · rintro (h | h) <;> simpa using subset_and_sum_eq_of_mem_powersetCard_filter h
  rw [this, sum_union (disjoint_powersetCard_of_ne (by decide) _ _), sum_powersetCard_one]

variable {Y : Finset κ} {g' : κ → ℤ}

/-- If `g` is positive on `X` and `g'` is positive on `Y`, this evaluates the sum of `F M C` over
the pairs of subsets `M ⊆ X` and `C ⊆ Y` for which the total of `g` over `M` and the total of `g'`
over `C` add up to `2`. In such a pair, either `C` is empty and `M` is a point of value `2` or two
points of value `1`, or each of `M` and `C` is a point of value `1`, or `M` is empty and `C` is a
point of value `2` or two points of value `1`. -/
theorem sum_powerset_sum_powerset_ite_eq_two (hX : ∀ a ∈ X, 0 < g a)
    (hY : ∀ a ∈ Y, 0 < g' a) (F : Finset ι → Finset κ → N) :
    ∑ M ∈ X.powerset, ∑ C ∈ Y.powerset,
        (if ∑ a ∈ M, g a + ∑ a ∈ C, g' a = 2 then F M C else 0) =
      ∑ a ∈ X with g a = 2, F {a} ∅ + ∑ M ∈ (X.filter (g · = 1)).powersetCard 2, F M ∅ +
        ∑ a ∈ X with g a = 1, ∑ b ∈ Y with g' b = 1, F {a} {b} +
        (∑ b ∈ Y with g' b = 2, F ∅ {b} + ∑ C ∈ (Y.filter (g' · = 1)).powersetCard 2, F ∅ C) := by
  have hsplit : ∀ M ∈ X.powerset, ∀ C ∈ Y.powerset,
      (if ∑ a ∈ M, g a + ∑ a ∈ C, g' a = 2 then F M C else 0) =
        (if ∑ a ∈ M, g a = 2 then (if ∑ a ∈ C, g' a = 0 then F M C else 0) else 0) +
        (if ∑ a ∈ M, g a = 1 then (if ∑ a ∈ C, g' a = 1 then F M C else 0) else 0) +
        (if ∑ a ∈ M, g a = 0 then (if ∑ a ∈ C, g' a = 2 then F M C else 0) else 0) :=
    fun M hM C hC => by
      have := card_le_sum_of_subset hX (mem_powerset.mp hM)
      have := card_le_sum_of_subset hY (mem_powerset.mp hC)
      split_ifs <;> first | omega | simp
  rw [sum_congr rfl fun M hM => sum_congr rfl (hsplit M hM)]
  simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero]
  simp_rw [sum_powerset_ite_sum_eq_zero hY, sum_powerset_ite_sum_eq_one hY,
    sum_powerset_ite_sum_eq_two hY]
  rw [sum_powerset_ite_sum_eq_two hX (fun M => F M ∅),
    sum_powerset_ite_sum_eq_one hX (fun M => ∑ b ∈ Y with g' b = 1, F M {b}),
    sum_powerset_ite_sum_eq_zero hX (fun M =>
      ∑ b ∈ Y with g' b = 2, F M {b} + ∑ C ∈ (Y.filter (g' · = 1)).powersetCard 2, F M C)]

end SmallSum

end Finset

namespace TauCeti

open Finset
open scoped Finset

/-- **A product over the subsets of a finite set `s` with at least two elements splits into four
parts**: the empty set, the singletons, the subsets with at least two elements other than `s`, and
`s` itself. -/
@[to_additive /-- **A sum over the subsets of a finite set `s` with at least two elements splits
into four parts**: the empty set, the singletons, the subsets with at least two elements other than
`s`, and `s` itself. -/]
theorem prod_powerset_eq_mul_prod_singleton_mul_prod_filter_mul {α M : Type*} [DecidableEq α]
    [CommMonoid M] {s : Finset α} (hs : 1 < s.card) (f : Finset α → M) :
    ∏ S ∈ s.powerset, f S = f ∅ * (∏ a ∈ s, f {a}) *
      (∏ S ∈ s.powerset.filter (fun S : Finset α ↦ 1 < S.card ∧ S ≠ s), f S) * f s := by
  rw [← mul_prod_erase _ _ (mem_powerset.2 (empty_subset s)),
    ← mul_prod_erase (s.powerset.erase ∅) _
      (mem_erase.2 ⟨(card_pos.1 (by omega)).ne_empty, mem_powerset_self s⟩),
    ← prod_filter_mul_prod_filter_not ((s.powerset.erase ∅).erase s) fun S ↦ S.card = 1]
  -- The subsets of cardinality one are the singletons of elements of `s`.
  have hsing : ((s.powerset.erase ∅).erase s).filter (fun S : Finset α ↦ S.card = 1) =
      s.image fun a : α ↦ ({a} : Finset α) := by
    ext S
    simp only [mem_filter, mem_erase, mem_powerset, mem_image, card_eq_one]
    grind
  -- The remaining nonempty proper subsets are those with at least two elements.
  have hbig : ((s.powerset.erase ∅).erase s).filter (fun S : Finset α ↦ ¬ S.card = 1) =
      s.powerset.filter fun S : Finset α ↦ 1 < S.card ∧ S ≠ s := by
    ext S
    simp only [mem_filter, mem_erase, mem_powerset, ne_empty_iff_nonempty, ← card_pos]
    grind
  rw [hsing, hbig, prod_image fun _ _ _ _ h ↦ singleton_inj.1 h]
  ac_rfl

/-- A product `∏ i ∈ s, fᵢ = 1` with a factor `fᵢ ≠ 1` has a minimal trivial subproduct with at
least two factors: an index set `I ⊆ s` with `∏ i ∈ I, fᵢ = 1` such that no nonempty proper subset
of `I` has trivial product. -/
@[to_additive exists_minimal_vanishing_subsum /-- A sum `∑ i ∈ s, fᵢ = 0` with a nonzero term has a
minimal vanishing subsum with at least two terms: an index set `I ⊆ s` with `∑ i ∈ I, fᵢ = 0` such
that no nonempty proper subset of `I` has vanishing sum. Applied to a linear relation
`∑ cᵢxᵢ = 0` among the unknowns of a unit equation, it yields a nondegenerate homogeneous solution
on a subset `I` of at least two of the unknowns; dividing by one of its terms then gives a
nondegenerate solution of an equation in `|I| - 1` unknowns. -/]
theorem exists_minimal_subprod_eq_one {ι M : Type*} [CommMonoid M] {s : Finset ι} {f : ι → M}
    (h : ∏ i ∈ s, f i = 1) (hf : ∃ i ∈ s, f i ≠ 1) :
    ∃ I ⊆ s, 2 ≤ #I ∧ ∏ i ∈ I, f i = 1 ∧ ∀ J ⊂ I, J.Nonempty → ∏ i ∈ J, f i ≠ 1 := by
  classical
  let t := s.filter (f · ≠ 1)
  have ht : t.Nonempty := filter_nonempty_iff.mpr hf
  have ht1 : ∏ i ∈ t, f i = 1 := (prod_filter_ne_one (f := f) s).trans h
  obtain ⟨I, hIt, hIne, hI1, hImin⟩ := exists_minimal_nonempty_subprod_eq ht f
  rw [ht1] at hI1 hImin
  refine ⟨I, hIt.trans (filter_subset _ s), ?_, hI1, hImin⟩
  by_contra! hI
  obtain ⟨i, hi⟩ := hIne
  exact (mem_filter.mp (hIt hi)).2 (eq_of_card_le_one_of_prod_eq (Nat.lt_succ_iff.mp hI) hI1 i hi)

section SignCharacters

variable {K κ : Type*} [CommRing K] [NoZeroDivisors K] [DecidableEq κ]

/-- The sign characters `S ↦ (-1)^|S ∩ Q|`, `Q ⊆ J`, separate the subsets of `J` when `2 ≠ 0`:
if `Σ_{S ⊆ J} c_S (-1)^|S ∩ Q| = 0` for every `Q ⊆ J`, then every `c_S`, `S ⊆ J`, vanishes. -/
theorem eq_zero_of_sum_powerset_neg_one_pow_card_inter (h2 : (2 : K) ≠ 0) (J : Finset κ)
    (c : Finset κ → K)
    (h : ∀ Q ⊆ J, ∑ S ∈ J.powerset, c S * (-1) ^ #(S ∩ Q) = 0) : ∀ S ⊆ J, c S = 0 := by
  induction J using Finset.induction_on generalizing c with
  | empty =>
    intro S hS
    have := h ∅ (empty_subset _)
    rw [subset_empty.mp hS]
    simpa using this
  | insert a J ha ih =>
    have hnot {S : Finset κ} (hS : S ∈ J.powerset) : a ∉ S := fun h => ha (mem_powerset.mp hS h)
    -- The sums over `Q` and over `insert a Q` are `E₀ + E₁` and `E₀ - E₁`.
    have hQ (Q : Finset κ) (hQ : Q ⊆ J) :
        ∑ S ∈ J.powerset, c S * (-1) ^ #(S ∩ Q) +
          ∑ S ∈ J.powerset, c (insert a S) * (-1) ^ #(S ∩ Q) = 0 := by
      have haQ : a ∉ Q := fun h => ha (hQ h)
      rw [← h Q (hQ.trans (subset_insert a J)), sum_powerset_insert ha]
      congr 1
      exact sum_congr rfl fun S _ => by rw [insert_inter_of_notMem haQ]
    have hQ' (Q : Finset κ) (hQ : Q ⊆ J) :
        ∑ S ∈ J.powerset, c S * (-1) ^ #(S ∩ Q) -
          ∑ S ∈ J.powerset, c (insert a S) * (-1) ^ #(S ∩ Q) = 0 := by
      have haQ : a ∉ Q := fun h => ha (hQ h)
      rw [← h (insert a Q) (insert_subset_insert a hQ), sum_powerset_insert ha, sub_eq_add_neg,
        ← sum_neg_distrib]
      congr 1
      · exact sum_congr rfl fun S hS => by rw [inter_insert_of_notMem (hnot hS)]
      · refine sum_congr rfl fun S _ => ?_
        rw [← insert_inter_distrib, card_insert_of_notMem fun h => haQ (mem_inter.mp h).2,
          pow_succ]
        ring
    have h₀ : ∀ S ⊆ J, c S = 0 := ih c fun Q hQs => by
      have := congrArg₂ (· + ·) (hQ Q hQs) (hQ' Q hQs)
      simp only [add_add_sub_cancel, ← two_mul] at this
      rw [mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h2
    have h₁ : ∀ S ⊆ J, c (insert a S) = 0 := ih (fun S => c (insert a S)) fun Q hQs => by
      have := congrArg₂ (· - ·) (hQ Q hQs) (hQ' Q hQs)
      simp only [add_sub_sub_cancel, ← two_mul] at this
      rw [sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h2
    intro S hS
    by_cases haS : a ∈ S
    · rw [← insert_erase haS]
      exact h₁ _ fun x hx => by
        have := hS (mem_of_mem_erase hx)
        exact (mem_insert.mp this).resolve_left (ne_of_mem_erase hx)
    · exact h₀ S fun x hx => (mem_insert.mp (hS hx)).resolve_left fun h => haS (h ▸ hx)

end SignCharacters

end TauCeti
