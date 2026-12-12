/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Data.Nat.Cast.Order.Basic
import TauCeti.Algebra.Order.BigOperators.Group.Multiset

/-!
# Order bounds for finset sums and products

In a lattice-ordered additive commutative group, a sum of `#s` terms, each bounded by `B` in
absolute value, is bounded by `#s • B` in absolute value. This is the crude estimate used when a
bound on each term of a finite average or a counting sum is summed over the index set.

In a linearly ordered commutative monoid, a finite product of nonempty finite maxima is the
maximum, over all choices of one index from each family, of the corresponding products. This is
the order analogue of `Finset.prod_univ_sum`, which expands a product of sums as a sum over the
same choices. Additively, a sum of row maxima is bounded by `b` exactly when every choice of one
row per component has sum at most `b`.

## Main results

* `Finset.abs_sum_le_card_nsmul`: `|∑ i ∈ s, f i| ≤ #s • B` when `|f i| ≤ B` for every `i ∈ s`.
* `Finset.card_nsmul_le_sum_sum_of_exists_le`: the total of a finite family of nonnegative
  weights bounds the cardinality of a subset times the threshold reached at each of its points.
* `Finset.le_sum_mul_of_pos`: a term `k a` of positive weight `N a` is at most the weighted sum
  `∑ b ∈ s, N b * k b` of natural numbers.
* `Finset.sum_range_card_le_sum`: the sum of a finset of naturals is at least the sum of the
  initial segment with the same cardinality.
* `Finset.one_le_prod_of_subset_of_one_le_prod`, `Finset.sum_nonneg_of_subset_of_sum_nonneg`:
  a nonnegative sum stays nonnegative when it drops terms that are at most each kept term.
* `Finset.prod_univ_sup'`, `Finset.sum_univ_sup'`: `∏ i, (t i).sup' (f i)` is the maximum of
  `∏ i, f i (x i)` over `x ∈ Fintype.piFinset t`, and likewise for sums.
* `TauCeti.sum_filter_nonneg_of_sum_eq_zero`: every prefix sum of a zero-sum signed family whose
  nonnegative terms precede its negative terms is nonnegative.
* `TauCeti.sum_filter_le_sum_filter_of_nonneg_of_nonpos`: any filtered sum of a signed family is
  bounded above by the sum over its nonnegative part.
-/

public section

open Fintype

namespace Finset

/-- Bound a finite sum by a nonnegative threshold at every point and an additional
upper bound at each point where the threshold is reached. -/
theorem sum_le_card_nsmul_add_card_filter_nsmul {ι A : Type*} [AddCommMonoid A]
    [LinearOrder A] [IsOrderedAddMonoid A] (s : Finset ι) (f : ι → A) (t M : A)
    (ht : 0 ≤ t) (hf : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i ≤ s.card • t + (s.filter fun i ↦ t ≤ f i).card • M := by
  calc
    _ ≤ ∑ i ∈ s, (t + if t ≤ f i then M else 0) := by
      refine sum_le_sum fun i hi ↦ ?_
      split_ifs with h
      · exact (hf i hi).trans (le_add_of_nonneg_left ht)
      · simpa using (not_le.mp h).le
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

section AbsSum

variable {ι R : Type*} [AddCommGroup R] [Lattice R] [IsOrderedAddMonoid R]

/-- A sum of terms with absolute value at most `B` has absolute value at most `#s • B`. -/
theorem abs_sum_le_card_nsmul {s : Finset ι} {f : ι → R} {B : R} (h : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, f i| ≤ #s • B :=
  Multiset.abs_sum_map_le_card_nsmul s.val f h

end AbsSum

/-- A counting form of Markov's inequality for a finite family of weight functions. Each term
counted by `s` reaches the common threshold `r` in at least one of the weights indexed by `I`. -/
theorem card_nsmul_le_sum_sum_of_exists_le {α ι R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] (s : Finset α) {t : Finset α} (hst : s ⊆ t) (I : Finset ι)
    (w : ι → α → R) {r : R} (hw : ∀ i ∈ I, ∀ x ∈ t, 0 ≤ w i x)
    (hr : ∀ x ∈ s, ∃ i ∈ I, r ≤ w i x) : s.card • r ≤ ∑ i ∈ I, ∑ x ∈ t, w i x := by
  calc
    _ ≤ ∑ x ∈ s, ∑ i ∈ I, w i x := s.card_nsmul_le_sum _ _ fun x hx ↦ by
      obtain ⟨i, hi, hrx⟩ := hr x hx
      exact hrx.trans (single_le_sum (fun j hj ↦ hw j hj x (hst hx)) hi)
    _ ≤ ∑ x ∈ t, ∑ i ∈ I, w i x :=
      sum_le_sum_of_subset_of_nonneg hst fun x hx _ ↦ sum_nonneg fun i hi ↦ hw i hi x hx
    _ = _ := sum_comm

/-- A term `k a` of positive weight `N a` is at most the weighted sum `∑ b ∈ s, N b * k b` of
natural numbers. -/
theorem le_sum_mul_of_pos {ι : Type*} {s : Finset ι} {N k : ι → ℕ} {a : ι} (ha : a ∈ s)
    (hN : 0 < N a) : k a ≤ ∑ b ∈ s, N b * k b :=
  (Nat.le_mul_of_pos_left (k a) hN).trans
    (single_le_sum_of_canonicallyOrdered (f := fun b ↦ N b * k b) ha)

/-- Among finsets of natural numbers with a given cardinality, the initial segment has
the least sum. -/
theorem sum_range_card_le_sum (s : Finset ℕ) : ∑ j ∈ range s.card, j ≤ ∑ j ∈ s, j := by
  let e := (Nat.castOrderEmbedding (α := ℤ)).toEmbedding
  have h := sum_range_le_sum (s := s.map e) (c := 0) fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := mem_map.mp hz
    simpa only [e, RelEmbedding.coe_toEmbedding, Nat.castOrderEmbedding_apply] using
      Int.natCast_nonneg a
  simp only [card_map, zero_add, sum_map, e, RelEmbedding.coe_toEmbedding,
    Nat.castOrderEmbedding_apply] at h
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_sum] using h

/-- If `s ⊆ t` and every term of `f` on `s` is at least every term on `t \ s`, then a product
over `t` that is at least `1` stays at least `1` when it is restricted to `s`. -/
@[to_additive sum_nonneg_of_subset_of_sum_nonneg /-- If `s ⊆ t` and every term of `f` on `s` is
at least every term on `t \ s`, then a nonnegative sum over `t` stays nonnegative when it is
restricted to `s`. -/]
theorem one_le_prod_of_subset_of_one_le_prod {ι M : Type*} [CommMonoid M] [LinearOrder M]
    [MulLeftMono M] {s t : Finset ι} {f : ι → M} (hst : s ⊆ t)
    (hf : ∀ i ∈ s, ∀ j ∈ t, j ∉ s → f j ≤ f i) (ht : 1 ≤ ∏ i ∈ t, f i) :
    1 ≤ ∏ i ∈ s, f i := by
  by_cases h : ∀ j ∈ t, j ∉ s → f j ≤ 1
  · exact ht.trans (prod_le_prod_of_subset_of_le_one hst h)
  · push Not at h
    obtain ⟨j, hjt, hjs, hfj⟩ := h
    exact one_le_prod fun i hi ↦ hfj.le.trans (hf i hi j hjt hjs)

section ProdSup

variable {ι M : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M]

/-- A product of nonempty finite maxima is the maximum of the products over all choices of one
index from each family. -/
@[to_additive /-- A sum of nonempty finite maxima is the maximum of the sums over all choices of
one index from each family. -/]
theorem prod_univ_sup' (t : ∀ i, Finset (κ i)) (ht : ∀ i, (t i).Nonempty) (f : ∀ i, κ i → M) :
    ∏ i, (t i).sup' (ht i) (f i) =
      (piFinset t).sup' (piFinset_nonempty.2 ht) fun x => ∏ i, f i (x i) := by
  refine le_antisymm ?_ <| sup'_le _ _ fun x hx =>
    prod_le_prod fun i _ => le_sup' (f i) (mem_piFinset.1 hx i)
  choose x hx hxf using fun i => exists_mem_eq_sup' (ht i) (f i)
  calc ∏ i, (t i).sup' (ht i) (f i) = ∏ i, f i (x i) := prod_congr rfl fun i _ => hxf i
    _ ≤ _ := le_sup' (fun x => ∏ i, f i (x i)) (mem_piFinset.2 hx)

end ProdSup

end Finset

namespace TauCeti

/-- **Prefix nonnegativity for a zero-sum signed family.** If `∑ k ∈ S, x k = 0` with `x ≥ 0` on
`p` and `x ≤ 0` on `¬p`, and `q` is down-closed with respect to `p` (whenever `p i`, `¬p j`, and
`q j`, we have `q i`), then `0 ≤ ∑ k ∈ S with q k, x k`. -/
theorem sum_filter_nonneg_of_sum_eq_zero {ι R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] {S : Finset ι} {p q : ι → Prop} [DecidablePred q] {x : ι → R}
    (hq : ∀ i ∈ S, ∀ j ∈ S, p i → ¬p j → q j → q i) (hsum : ∑ k ∈ S, x k = 0)
    (hpos : ∀ k ∈ S, p k → 0 ≤ x k) (hneg : ∀ k ∈ S, ¬p k → x k ≤ 0) :
    0 ≤ ∑ k ∈ S with q k, x k := by
  by_cases h : ∀ k ∈ S, q k → 0 ≤ x k
  · exact Finset.sum_nonneg fun k hk ↦ h k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
  · push Not at h
    obtain ⟨j, hjS, hqj, hjneg⟩ := h
    have hnpj : ¬p j := fun hpj ↦ hjneg (hpos j hjS hpj)
    rw [← hsum, Finset.sum_filter]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    split_ifs with hqi
    · exact le_rfl
    · exact hneg i hi fun hpi ↦ hqi (hq i hi j hjS hpi hnpj hqj)

/-- **Upper bound by the nonnegative part.** If `x ≥ 0` on `p` and `x ≤ 0` on `¬p`, then for any
predicate `q`, `∑ k ∈ S with q k, x k ≤ ∑ k ∈ S with p k, x k`. -/
theorem sum_filter_le_sum_filter_of_nonneg_of_nonpos {ι R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] {S : Finset ι} {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    {x : ι → R} (hpos : ∀ k ∈ S, p k → 0 ≤ x k) (hneg : ∀ k ∈ S, ¬p k → x k ≤ 0) :
    ∑ k ∈ S with q k, x k ≤ ∑ k ∈ S with p k, x k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  split_ifs with hqk hpk hpk
  · exact le_rfl
  · exact hneg k hk hpk
  · exact hpos k hk hpk
  · exact le_rfl

end TauCeti
