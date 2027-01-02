/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Data.Finset.Basic

/-!
# Filtered products

Weakening the condition `P` of a filtered product over `s` to `P i ∨ i = c`, for a point `c`
with `¬P c`, multiplies the product by the factor at `c` exactly when `c ∈ s`. This is the
bookkeeping that adds a closed endpoint to a sum over the points of a finite set in an open
interval.

For a family `u` in a commutative monoid with levels `k : ι → ℕ`, if the products
`∏_{i ∈ s} u i ^ (k i - j)` equal one for all `j`, then so do the products of the `u i` of each
level `m ≥ 1`.

## Main results

* `Finset.prod_filter_eq_prod_subtype_of_injective`,
  `Finset.sum_filter_eq_sum_subtype_of_injective`: reindexing along an injective map from a
  subtype onto the filtered indices.
* `Finset.prod_filter_or_eq_of_not`, `Finset.sum_filter_or_eq_of_not`: adjoining one point to
  the condition of a filtered product or sum.
* `Finset.prod_filter_div_prod_filter_of_iff`, `Finset.sum_filter_sub_sum_filter_of_iff`: the
  quotient or difference of two filtered products or sums whose conditions differ at one point.
* `Finset.prod_filter_eq_one_of_ne`, `Finset.sum_filter_eq_zero_of_ne`: a filtered product or sum
  is trivial when every nontrivial factor fails the condition.
* `Finset.prod_subtype_eq_prod_of_mem`, `Finset.sum_subtype_eq_sum_of_mem`: reindexing a product or
  sum over `Subtype p` to a finite superset `s` when the factors on `s` outside `p` are trivial.
* `Finset.prod_filter_eq_one_of_forall_prod_pow_tsub_eq_one`: the level products of a family are
  trivial when all its truncated power products are.
* `Finset.prod_filter_product`, `Finset.sum_filter_product`: rewriting a filtered product or sum
  over `s ×ˢ t` as an iterated product or sum over `s` and the filtered fiber in `t`.
* `Finset.prod_filter_product_product_and`, `Finset.sum_filter_product_product_and`: peeling the
  last coordinate off a filtered product or sum over `s ×ˢ t ×ˢ u` with a conjunctive predicate.
* `Finset.prod_prod_filter_eq_prod_pow_card`, `Finset.sum_sum_filter_eq_sum_card_nsmul`: a product
  or sum over `k` of filtered products or sums over `i` counts, for each `i`, the `k` selecting it.
* `Finset.prod_prod_filter_of_existsUnique`, `Finset.sum_sum_filter_of_existsUnique`: if exactly one
  `k` selects each `i`, the result is the product or sum over all `i`.
* `Finset.prod_ite_one_eq_pow`, `Finset.sum_ite_zero_eq_nsmul`: multiplying (or summing) a constant
  gated by `p` over `s` raises it to (or scales it by) `#{i ∈ s | p i}`.
* `Finset.prod_ite_eq_pow_card_mul`, `Finset.sum_ite_eq_card_nsmul_add`: a two-valued product or
  sum counts a baseline at every index and a correction at the indices satisfying the predicate.
* `Finset.prod_subtype_le_eq_mul_lt`, `Finset.sum_subtype_le_eq_add_lt`: for an injective ranking,
  the product or sum over `{j // o j ≤ o k}` splits off the `k`-th factor from `{j // o j < o k}`.
* `Finset.prod_filter_le_div_prod_filter_lt`, `Finset.sum_filter_le_sub_sum_filter_lt`: on a linear
  order, the quotient of the products over the indices `≤ n` and `< k`, or the difference of the
  sums, is the product or sum over the indices in `[k, n]`.
* `Finset.prod_apply_min_min_eq_prod_filter_lt`, `Finset.sum_apply_min_min_eq_sum_filter_lt`: a
  product or sum over intervals `(s i, t i]` truncated at `T`, whose factors at degenerate intervals
  are trivial, only involves the intervals with `s i < min (t i) T`.

## References

* `Finset.sum_sum_filter_of_existsUnique` generalizes a step in the proof of `cdSubst_sum_cdWord` in
  `EnumerativeCombinatorics/Permutation/CDIndex/BetaDescent.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa.
-/

public section

namespace Finset

/-- Reindex a filtered product by an injective dependent map whose image is exactly the
set of indices satisfying `q`. Only the subtype satisfying `p` needs a finite enumeration
on the source side. -/
@[to_additive /-- Reindex a filtered sum by an injective dependent map whose image is exactly
the set of indices satisfying `q`. Only the subtype satisfying `p` needs a finite enumeration
on the source side. -/]
theorem prod_filter_eq_prod_subtype_of_injective {ι κ M : Type*} [Fintype κ] [CommMonoid M]
    (p : ι → Prop) [Fintype (Subtype p)] (q : κ → Prop) [DecidablePred q]
    (op : ∀ r, p r → κ)
    (inj : ∀ {r s} {hr : p r} {hs : p s}, op r hr = op s hs → r = s)
    (image : ∀ y, q y ↔ ∃ r h, op r h = y)
    (f : κ → M) :
    ∏ y with q y, f y = ∏ r : {r // p r}, f (op r.val r.property) := by
  symm
  refine prod_bij (fun r _ ↦ op r.val r.property)
    (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, (image _).mpr ⟨r, _, rfl⟩⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (inj h)) ?_ (fun _ _ ↦ rfl)
  intro y hy
  obtain ⟨r, hr, he⟩ := (image y).mp (mem_filter.mp hy).2
  exact ⟨⟨r, hr⟩, mem_univ _, he⟩

/-- Multiplying `if p i then a else 1` over `s` raises `a` to the number of elements of `s`
satisfying `p`. -/
@[to_additive /-- Summing `if p i then a else 0` over `s` scales `a` by the
number of elements of `s` satisfying `p`. -/]
theorem prod_ite_one_eq_pow {ι M : Type*} [CommMonoid M] (s : Finset ι) (p : ι → Prop)
    [DecidablePred p] (a : M) :
    (∏ i ∈ s, if p i then a else 1) = a ^ #{i ∈ s | p i} := by
  rw [← prod_filter, prod_const]

/-- In a two-valued product, count `v` at every index and multiply by `u / v` at the indices
satisfying `p`. -/
@[to_additive sum_ite_eq_card_nsmul_add /-- In a two-valued sum, count `v` at every index and add
`u - v` at the indices satisfying `p`. -/]
theorem prod_ite_eq_pow_card_mul {ι M : Type*} [CommGroup M] (s : Finset ι) (p : ι → Prop)
    [DecidablePred p] (u v : M) :
    (∏ i ∈ s, if p i then u else v) = v ^ s.card * (u / v) ^ (s.filter p).card := by
  rw [← prod_ite_one_eq_pow s p, pow_card_mul_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Adjoining a point `c` with `¬P c` to the condition `P` of a filtered product over `s`
multiplies it by the factor at `c` exactly when `c ∈ s`. -/
@[to_additive /-- Adjoining a point `c` with `¬P c` to the condition `P` of a filtered sum over
`s` adds the term at `c` exactly when `c ∈ s`. -/]
theorem prod_filter_or_eq_of_not {ι M : Type*} [DecidableEq ι] [CommMonoid M]
    (s : Finset ι) (f : ι → M) (P : ι → Prop) [DecidablePred P] {c : ι} (hc : ¬P c) :
    ∏ i ∈ s with P i ∨ i = c, f i = (∏ i ∈ s with P i, f i) * if c ∈ s then f c else 1 := by
  rw [filter_or, prod_union (by grind [disjoint_filter]), filter_eq']
  split_ifs <;> simp

/-- If, on `s`, the condition `p` holds exactly where `q` holds or at a point `a` with `¬q a` when
`c` holds, the product over the indices of `s` satisfying `p` divided by the product over those
satisfying `q` is the factor at `a` when `a ∈ s` and `c` hold, and `1` otherwise. -/
@[to_additive /-- If, on `s`, the condition `p` holds exactly where `q` holds or at a point `a`
with `¬q a` when `c` holds, the sum over the indices of `s` satisfying `p` minus the sum over those
satisfying `q` is the term at `a` when `a ∈ s` and `c` hold, and `0` otherwise. -/]
theorem prod_filter_div_prod_filter_of_iff {ι G : Type*} [DecidableEq ι] [CommGroup G]
    (s : Finset ι) (f : ι → G) {p q : ι → Prop} [DecidablePred p] [DecidablePred q] {c : Prop}
    [Decidable c] {a : ι} (h : ∀ i ∈ s, p i ↔ q i ∨ i = a ∧ c) (ha : ¬q a) :
    (∏ i ∈ s with p i, f i) / ∏ i ∈ s with q i, f i = if a ∈ s ∧ c then f a else 1 := by
  by_cases hc : c
  · rw [show s.filter p = s.filter fun i => q i ∨ i = a from
      filter_congr fun i hi => by simp [h i hi, hc], prod_filter_or_eq_of_not s f q ha,
      mul_div_cancel_left]
    simp [hc]
  · rw [show s.filter p = s.filter q from filter_congr fun i hi => by simp [h i hi, hc],
      div_self']
    simp [hc]

/-- If no index of `s` with a nontrivial factor satisfies `p`, the product of `f` over the indices
of `s` satisfying `p` is `1`. -/
@[to_additive /-- If no index of `s` with a nonzero term satisfies `p`, the sum of `f` over the
indices of `s` satisfying `p` is `0`. -/]
theorem _root_.Finset.prod_filter_eq_one_of_ne {ι M : Type*} [CommMonoid M] {s : Finset ι}
    {f : ι → M} {p : ι → Prop} [DecidablePred p] (h : ∀ i ∈ s, f i ≠ 1 → ¬p i) :
    ∏ i ∈ s with p i, f i = 1 :=
  prod_eq_one fun i hi =>
    by_contra fun hfi => h i (mem_filter.mp hi).1 hfi (mem_filter.mp hi).2

/-- If `s` contains every element satisfying `p` and `f` equals `1` on `s` outside `p`, then the
product of `f` over `Subtype p` equals its product over `s`. Unlike `Finset.prod_congr_set`, the
ambient type `ι` need not be finite. -/
@[to_additive /-- If `s` contains every element satisfying `p` and `f` vanishes on `s` outside `p`,
then the sum of `f` over `Subtype p` equals its sum over `s`. Unlike `Finset.sum_congr_set`, the
ambient type `ι` need not be finite. -/]
theorem prod_subtype_eq_prod_of_mem {ι M : Type*} [CommMonoid M]
    {p : ι → Prop} [Fintype (Subtype p)] (s : Finset ι)
    (hs : ∀ x, p x → x ∈ s) (f : ι → M) (hf : ∀ x ∈ s, ¬p x → f x = 1) :
    (∏ x : Subtype p, f x) = ∏ x ∈ s, f x := by
  classical
  rw [← prod_subtype (s.filter p) (by grind)]
  exact prod_filter_of_ne fun x hx hfx => by_contra (hfx <| hf x hx ·)

/-- If `∏_{i ∈ s} u i ^ (k i - j) = 1` for every `j`, then the product of the `u i` with `k i = m`
is `1` for every `m ≥ 1`. -/
theorem prod_filter_eq_one_of_forall_prod_pow_tsub_eq_one {ι M : Type*}
    [CommMonoid M] (s : Finset ι) (k : ι → ℕ) (u : ι → M)
    (h : ∀ j, ∏ i ∈ s, u i ^ (k i - j) = 1) {m : ℕ} (hm : 0 < m) :
    ∏ i ∈ s with k i = m, u i = 1 := by
  -- Lowering `j` by one multiplies the product by the factors with `j < k i`, so these
  -- products are all trivial.
  have hgt (j : ℕ) : ∏ i ∈ s with j < k i, u i = 1 := by
    have hj : ∏ i ∈ s, u i ^ (k i - j) =
        (∏ i ∈ s, u i ^ (k i - (j + 1))) * ∏ i ∈ s with j < k i, u i := by
      rw [prod_filter, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      split_ifs with hji
      · rw [← pow_succ]
        congr 1
        omega
      · rw [mul_one]
        congr 1
        omega
    rwa [h, h, one_mul, eq_comm] at hj
  -- The factors with `m - 1 < k i` are those with `k i = m` and those with `m < k i`.
  calc ∏ i ∈ s with k i = m, u i
      = (∏ i ∈ s with k i = m, u i) * ∏ i ∈ s with m < k i, u i := by rw [hgt, mul_one]
    _ = ∏ i ∈ s with m - 1 < k i, u i := by
        simp only [prod_filter, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ ↦ ?_
        split_ifs <;> first | omega | simp
    _ = 1 := hgt _

/-- A product over a filtered Cartesian product `s ×ˢ t` equals the iterated product over `a ∈ s`
and the filtered fiber `b ∈ t` satisfying `p a b`. -/
@[to_additive /-- A sum over a filtered Cartesian product `s ×ˢ t` equals the iterated sum over
`a ∈ s` and the filtered fiber `b ∈ t` satisfying `p a b`. -/]
theorem prod_filter_product {α β M : Type*} [CommMonoid M] (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [DecidableRel p] (f : α → β → M) :
    (∏ e ∈ s ×ˢ t with p e.1 e.2, f e.1 e.2) = ∏ a ∈ s, ∏ b ∈ t with p a b, f a b := by
  simp_rw [prod_filter, prod_product]

/-- A product over `s ×ˢ t ×ˢ u` filtered by `p x.1 x.2.1 ∧ q x.1 x.2.1 x.2.2` equals the product
over pairs `e ∈ s ×ˢ t` satisfying `p e.1 e.2` of the inner product over `c ∈ u` satisfying
`q e.1 e.2 c`. -/
@[to_additive /-- A sum over `s ×ˢ t ×ˢ u` filtered by `p x.1 x.2.1 ∧ q x.1 x.2.1 x.2.2` equals the
sum over pairs `e ∈ s ×ˢ t` satisfying `p e.1 e.2` of the inner sum over `c ∈ u` satisfying
`q e.1 e.2 c`. -/]
theorem prod_filter_product_product_and {α β γ M : Type*} [CommMonoid M]
    (s : Finset α) (t : Finset β) (u : Finset γ)
    (p : α → β → Prop) [DecidableRel p] (q : α → β → γ → Prop) [∀ a b, DecidablePred (q a b)]
    (f : α → β → γ → M) :
    (∏ x ∈ s ×ˢ t ×ˢ u with p x.1 x.2.1 ∧ q x.1 x.2.1 x.2.2, f x.1 x.2.1 x.2.2) =
      ∏ e ∈ s ×ˢ t with p e.1 e.2, ∏ c ∈ u with q e.1 e.2 c, f e.1 e.2 c := by
  simp_rw [prod_filter, prod_product]
  refine prod_congr rfl fun a _ ↦ prod_congr rfl fun b _ ↦ ?_
  by_cases hp : p a b <;> simp [hp]

/-- A product over `k ∈ s` of the products of `f` over the indices `i ∈ t` selected by `p i k` is
the product over `i ∈ t` of `f i` raised to the number of `k ∈ s` selecting `i`. -/
@[to_additive sum_sum_filter_eq_sum_card_nsmul /-- A sum over `k ∈ s` of the sums of `f` over the
indices `i ∈ t` selected by `p i k` is the sum over `i ∈ t` of `f i`, counted as many times as there
are `k ∈ s` selecting `i`. -/]
theorem prod_prod_filter_eq_prod_pow_card {ι κ M : Type*} [CommMonoid M] (s : Finset κ)
    (t : Finset ι) (f : ι → M) (p : ι → κ → Prop) [∀ i, DecidablePred (p i)] :
    ∏ k ∈ s, ∏ i ∈ t with p i k, f i = ∏ i ∈ t, f i ^ #{k ∈ s | p i k} := by
  -- Mathlib's double counting with the relation `r k i := p i k`, then a constant inner product.
  simpa only [bipartiteAbove, bipartiteBelow, prod_const] using
    prod_prod_bipartiteAbove_eq_prod_prod_bipartiteBelow (s := s) (t := t)
      (r := fun k i ↦ p i k) fun _ i ↦ f i

/-- If exactly one `k ∈ s` selects each index `i ∈ t`, in the sense that `p i k` holds, then the
product over `k ∈ s` of the products of `f` over the indices selected by `k` is the product of `f`
over `t`. For instance, `p` can be an equivalence relation and `s` a system of representatives of
its classes. -/
@[to_additive /-- If exactly one `k ∈ s` selects each index `i ∈ t`, in the sense that `p i k`
holds, then the sum over `k ∈ s` of the sums of `f` over the indices selected by `k` is the sum of
`f` over `t`. For instance, `p` can be an equivalence relation and `s` a system of representatives
of its classes. -/]
theorem prod_prod_filter_of_existsUnique {ι κ M : Type*} [CommMonoid M] (s : Finset κ)
    (t : Finset ι) (f : ι → M) (p : ι → κ → Prop) [∀ i, DecidablePred (p i)]
    (h : ∀ i ∈ t, ∃! k, k ∈ s ∧ p i k) :
    ∏ k ∈ s, ∏ i ∈ t with p i k, f i = ∏ i ∈ t, f i := by
  rw [prod_prod_filter_eq_prod_pow_card]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [card_eq_one_iff_existsUnique.2 (by simpa only [mem_filter] using h i hi), pow_one]

/-- For an injective ranking `o : ι → α` into a linear order, the product over the closed initial
segment `{j // o j ≤ o k}` equals `f k` times the product over the strict initial segment
`{j // o j < o k}`. -/
@[to_additive /-- For an injective ranking `o : ι → α` into a linear order, the sum over the closed
initial segment `{j // o j ≤ o k}` equals `f k` plus the sum over the strict initial segment
`{j // o j < o k}`. -/]
theorem prod_subtype_le_eq_mul_lt {ι α M : Type*} [Fintype ι] [LinearOrder α] [CommMonoid M]
    {o : ι → α} (ho : Function.Injective o) (f : ι → M) (k : ι) :
    (∏ j : {j // o j ≤ o k}, f j) = f k * ∏ j : {j // o j < o k}, f j := by
  classical
  rw [← prod_subtype (univ.filter fun j ↦ o j ≤ o k) (fun _ ↦ mem_filter_univ _) f,
      ← prod_subtype (univ.filter fun j ↦ o j < o k) (fun _ ↦ mem_filter_univ _) f,
      filter_le_eq_insert_filter_lt ho k, prod_insert (by simp)]

/-- For `k ≤ n` in a linear order, the product over the indices `j ≤ n` of a finite set divided by
the product over its indices `j < k` is the product over its indices in `[k, n]`. -/
@[to_additive /-- For `k ≤ n` in a linear order, the sum over the indices `j ≤ n` of a finite set
minus the sum over its indices `j < k` is the sum over its indices in `[k, n]`. -/]
theorem prod_filter_le_div_prod_filter_lt {ι G : Type*} [LinearOrder ι] [CommGroup G]
    (s : Finset ι) (f : ι → G) {k n : ι} (hkn : k ≤ n) :
    (∏ j ∈ s with j ≤ n, f j) / ∏ j ∈ s with j < k, f j = ∏ j ∈ s with k ≤ j ∧ j ≤ n, f j := by
  rw [← prod_sdiff_eq_div (monotone_filter_right s fun j _ hj ↦ (hj.trans_le hkn).le),
    ← filter_and_not, filter_congr fun j _ ↦ by rw [not_lt, and_comm]]

/-- Let `f i a b` be trivial for `a = b`. In a product of the `f i` over intervals `(s i, t i]`
truncated at `T`, only the intervals with `s i < min (t i) T` contribute, and their left endpoint
is not truncated. -/
@[to_additive /-- Let `f i a b` vanish for `a = b`. In a sum of the `f i` over intervals
`(s i, t i]` truncated at `T`, only the intervals with `s i < min (t i) T` contribute, and their
left endpoint is not truncated. -/]
theorem prod_apply_min_min_eq_prod_filter_lt {ι α M : Type*} [LinearOrder α] [CommMonoid M]
    {I : Finset ι} {s t : ι → α} (T : α) {f : ι → α → α → M} (hst : ∀ i ∈ I, s i ≤ t i)
    (hf : ∀ i ∈ I, ∀ a, f i a a = 1) :
    ∏ i ∈ I, f i (min (s i) T) (min (t i) T) =
      ∏ i ∈ I with s i < min (t i) T, f i (s i) (min (t i) T) := by
  rw [prod_filter]
  refine prod_congr rfl fun i hi ↦ ?_
  split_ifs with h
  · rw [min_eq_left (h.le.trans (min_le_right _ _))]
  · rw [le_antisymm (min_le_min_right T (hst i hi)) (le_min (not_lt.1 h) (min_le_right _ _)),
      hf i hi]

end Finset
