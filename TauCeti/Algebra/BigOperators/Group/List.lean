/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.List.OfFn
import TauCeti.Algebra.Group.Action.SemiconjBy
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.List.ProdOfFn
import TauCeti.Data.List.TakeDrop
import TauCeti.Data.List.Zip

/-!
# Products along lists in a noncommutative monoid

Along a nonempty list `x :: l` forming a chain for a relation `r`, attach a set `V y` to each
entry `y`. If every entry `y` has `f y ∈ V y`, and multiplying `f y` onto `V z` lands in `V y`
whenever `z` is an entry of `l` with `r y z`, then the product of the `f y` along the list lies in
the set `V x` attached to its first entry.

The product of the first `m + n` terms of a sequence splits after the first `m`
(`List.prod_range_add`). A sequence can be chosen term by term, each term depending on the product
of the previous ones, while every initial product keeps a given property
(`List.exists_seq_prod_range_of_selector`). The product of the images of a list likewise splits
after its first `i` entries (`List.prod_map_take_mul_prod_map_drop`).

`List.prod_map_mul` splits the product of a list of pairwise products `f i * g i` into the product
of the `f i` times the product of the `g i`, in a commutative monoid. The same splitting holds in
any monoid as soon as each `g i` commutes with the first factors `f j` of the later entries, since
each `g i` can then be moved past the remaining first factors. Erasing an entry whose image is `1`
does not change the product of the images, in any monoid. Two orderings of a list have the same
product of images when every pair of entries whose relative order differs has commuting images.
When the images pairwise commute, the product of their `n`-th powers is the `n`-th power of their
product. The components of a product along a list of pairs are the products of the components,
for any multiplication and unit on the factors.

In a commutative monoid, replacing the entry `x` at position `j` by `f x` multiplies the product
of the images under `g` by `g (f x) / g x` (`List.prod_map_modify_mul`, written without division).

In a commutative monoid (and additively in an `AddCommMonoid`), products indexed by the positions
`i : Fin l.length` of a list split across concatenation (`List.prod_get_append`), reduce on a
replicated list to a `Finset.range` product (`List.prod_get_replicate`), and decompose a `flatMap`
of replicated blocks along `List.range n` by block offsets
(`List.prod_get_flatMap_replicate_range`). Along a weakly decreasing list, a product over the
positions `k` of terms depending on the entry `l[k]` and on the rank `#{j | l[k] ≤ l[j]} - k` of
`k` from the end of its block of equal entries regroups by distinct entries
(`List.SortedGE.prod_countP_sub_eq_prod_count`).

In a commutative group, the quotients of consecutive entries of a list `a :: l` closed up by an
end point `b` telescope: their product is `b / a` (`List.prod_zipWith_div_append_singleton_cons`).
Additively, the differences of consecutive entries sum to `b - a`
(`List.sum_zipWith_sub_append_singleton_cons`).
For a function along a nonempty list, `List.prod_consecutivePairs_div_eq_div` and
`List.sum_consecutivePairs_sub_eq_sub` telescope between its `head?` and `getLast?` endpoints.

The ordered product `b₀ ⋯ bₙ₋₁` of a tuple (`List.prod (List.ofFn b)`) is the product of the
ordered products of its first `k` and its last `n - k` entries, and is unchanged when two adjacent
entries are multiplied together first (`Fin.contractNth`), by associativity. More generally, a
nondecreasing path `0 = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = n` cuts the tuple into consecutive, possibly empty,
blocks, and the ordered product of the ordered products of the blocks is the ordered product of the
tuple (`List.prod_ofFn_prod_ofFn_blocks`). Multiplying its last
entry on the right by `e` multiplies the ordered product on the right by `e`. A tuple whose middle
entries all equal `c` has ordered product `g₀ cⁿ gₙ₊₁`. In a group, the powers `z ^ mᵢ` of an
element commuting with the `xᵢ` collect in front of the ordered product of the `z ^ mᵢ * xᵢ`,
and the ordered product of conjugating factors `uᵢ hᵢ uᵢ₊₁⁻¹` telescopes to `u₀ h₀ ⋯ hₙ₋₁ uₙ⁻¹`.
A sequence with `s (n + 1) = s n * f n` is, after time `n`, its value at `n` times the ordered
product of the later terms of `f`.

If the two routes through each cell of a rectangular grid give the same product,
then the two routes along its boundary also give the same product, with labels
multiplied in reverse traversal order.

The all-pairs product `List.pairProd c xs` multiplies `c x y` over all ordered pairs of positions
in `xs` with `x` preceding `y`, and is permutation-invariant when `c` is symmetric into a
commutative monoid.

The row and column inductions adapt `Mei/GroupTheory/Grid.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.

## Main results

* `List.prod_map_mem_of_isChain`: along a nonempty `r`-chain `x :: l`, the product of the `f y`
  lies in `V x`, when each `f y` lies in `V y` and `f y * V z ⊆ V y` for entries with `r y z`.
* `List.prod_map_take_mul_prod_map_drop`, `List.sum_map_take_add_sum_map_drop`: the product
  (sum) of the images of a list splits after its first `i` entries.
* `List.prod_map_reverse_mul_prod_map`: the product of the `f i` along the reversed list is a left
  inverse of the product of the `g i` along the list, when `f i * g i = 1` for every entry `i`.
* `List.prod_map_mul_of_pairwise_commute`: `∏ (f i * g i) = (∏ f i) * (∏ g i)` along a list,
  when each `g i` commutes with the `f j` of the later entries `j`.
* `List.prod_map_erase_of_eq_one`: `∏_{i ∈ l.erase a} f i = ∏_{i ∈ l} f i` when `f a = 1`.
* `List.prod_map_eq_of_perm`: two orderings of the same entries have the same product of images if
  the images of every inverted pair commute.
* `List.prod_map_pow_of_pairwise_commute`: `∏ f i ^ n = (∏ f i) ^ n` along a list whose images
  pairwise commute.
* `Prod.fst_list_prod`, `Prod.snd_list_prod` (and their additive counterparts): the components of
  a product along a list of pairs.
* `List.prod_map_modify_mul`, `List.sum_map_modify_add`: modifying one entry of a list changes the
  product (sum) of the images by the ratio (difference) of the new and old images.
* `List.prod_get_append`, `List.prod_get_replicate`, `List.prod_get_flatMap_replicate_range` (and
  their additive counterparts): position-indexed products over appended, replicated, and
  block-replicated lists.
* `List.SortedGE.prod_countP_sub_eq_prod_count`: along a weakly decreasing list `l`, the position
  `k` in a block of `m` equal entries `a` contributes the factor `g a (m - i)`, where `i` is the
  offset of `k` in its block, so the product regroups as `∏_a ∏_{s < m} g a (s + 1)`.
* `List.prod_zipWith_div_append_singleton_cons`, `List.sum_zipWith_sub_append_singleton_cons`:
  the quotients (differences) of consecutive entries of `a :: l`, closed up by `b`, have product
  `b / a` (sum `b - a`).
* `List.prod_consecutivePairs_div_eq_div`, `List.sum_consecutivePairs_sub_eq_sub`: function
  quotients (differences) along consecutive pairs telescope between the list's endpoints.
* `List.prod_ofFn_mul_prod_ofFn`: the ordered product of a tuple splits after its first `k`
  entries.
* `List.eq_mul_prod_ofFn_of_succ`, `List.eq_add_sum_ofFn_of_succ`: a sequence with
  `s (n + 1) = s n * f n` satisfies `s (n + d) = s n (fₙ ⋯ fₙ₊d₋₁)`.
* `List.prod_ofFn_prod_ofFn_blocks`: the ordered product along a cut of a tuple into consecutive
  blocks is the ordered product of the tuple.
* `List.prod_ofFn_contractNth`: contracting two adjacent entries of a tuple by multiplication does
  not change its ordered product.
* `List.prod_ofFn_update_last_mul`: multiplying the last entry of a tuple on the right by `e`
  multiplies its ordered product on the right by `e`.
* `List.prod_ofFn_eq_mul_pow_mul`: the ordered product of `(g₀, c, …, c, gₙ₊₁)` is `g₀ cⁿ gₙ₊₁`.
* `List.prod_ofFn_zpow_mul`: `∏ (z ^ mᵢ * xᵢ) = z ^ (∑ mᵢ) * ∏ xᵢ` when `z` commutes with the `xᵢ`.
* `List.prod_ofFn_mul_mul_inv`: `∏ (uᵢ hᵢ uᵢ₊₁⁻¹) = u₀ (∏ hᵢ) uₙ⁻¹` in a group.
* `List.prod_reverse_ofFn_grid_eq`: local equality of edge products implies equality of the two
  boundary products of a rectangular grid.
* `MonoidHom.foldr_ofFn_mul_map`: the right fold `x₀ * σ (x₁ * σ (x₂ * ⋯))` of a tuple is the
  ordered product of the `σ^[i] xᵢ`.
* `MonoidHom.exists_ofFn_tail_mul_map`: the tails of this right fold satisfy the recurrence
  `T j = x j * σ (T (j + 1))`, with `T 0` the ordered product and `T n = 1`.
* `List.sum_comp_prod_ofFn`: summing `f (g₀ ⋯ gₘ)` over all tuples in a finite group gives
  `|G| ^ m` times the sum of `f` over the group.
* `List.pairProd`, `List.Perm.pairProd_eq`: the product of `c x y` over all ordered pairs of
  positions in a list, and its invariance under permutations when `c` is symmetric.
* `TauCeti.map_list_pairProd`: a monoid homomorphism maps `List.pairProd c` to the pair product of
  the images.
* `Units.val_list_prod_map`: the value of a product of units along a list is the product of their
  values.
-/

public section

namespace List

section Range

variable {M : Type*} [Monoid M]

/-- The product of the first `m + n` terms of a sequence is the product of the first `m` terms
times the product of the `n` terms after them. -/
@[to_additive /-- The sum of the first `m + n` terms of a sequence is the sum of the first `m`
terms plus the sum of the `n` terms after them. -/]
theorem prod_range_add (x : ℕ → M) (m n : ℕ) :
    ((range (m + n)).map x).prod =
      ((range m).map x).prod * ((range n).map fun i ↦ x (m + i)).prod := by
  simp [range_add, Function.comp_def]

/-- Iterating a selector `f` from `1`: if a predicate `Q` holds at `1` and passes from `c` to
`c * f c`, there is a sequence `x` whose initial products all satisfy `Q`, each term being the
value of `f` at the initial product before it. -/
@[to_additive /-- Iterating a selector `f` from `0`: if a predicate `Q` holds at `0` and passes from
`c` to `c + f c`, there is a sequence `x` whose initial sums all satisfy `Q`, each term being the
value of `f` at the initial sum before it. -/]
theorem exists_seq_prod_range_of_selector {Q : M → Prop} {f : M → M} (h1 : Q 1)
    (hf : ∀ c, Q c → Q (c * f c)) :
    ∃ x : ℕ → M, (∀ n, Q ((range n).map x).prod) ∧ ∀ n, x n = f ((range n).map x).prod := by
  -- The initial products are the iterates of `c ↦ c * f c` from `1`.
  let c : ℕ → M := fun n ↦ (fun c ↦ c * f c)^[n] 1
  have hprod (n : ℕ) : ((range n).map fun k ↦ f (c k)).prod = c n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prod_range_succ, ih]
      exact (Function.iterate_succ_apply' (fun c : M ↦ c * f c) n 1).symm
  have hQ : Set.MapsTo (fun c ↦ c * f c) {c | Q c} {c | Q c} := hf
  exact ⟨fun k ↦ f (c k), fun n ↦ by rw [hprod]; exact hQ.iterate n h1, fun n ↦ by rw [hprod]⟩

end Range

section IsChain

variable {ι M : Type*} [MulOneClass M]

/-- **Induction along a chain.** Let `x :: l` be a chain for a relation `r`, and attach a set
`V y` to each entry `y`. If every entry `y` has `f y ∈ V y`, and multiplying `f y` onto an element
of `V z` lands in `V y` whenever `z` is an entry of `l` with `r y z`, then the product of the `f y`
along `x :: l` lies in `V x`. -/
theorem prod_map_mem_of_isChain {r : ι → ι → Prop} (f : ι → M) (V : ι → Set M) {x : ι}
    {l : List ι} (hl : (x :: l).IsChain r) (hbase : ∀ y ∈ x :: l, f y ∈ V y)
    (hstep : ∀ ⦃y z⦄, y ∈ x :: l → z ∈ l → r y z → ∀ q ∈ V z, f y * q ∈ V y) :
    ((x :: l).map f).prod ∈ V x := by
  induction l generalizing x with
  | nil => simpa using hbase x mem_cons_self
  | cons z l ih =>
    rw [isChain_cons_cons] at hl
    rw [map_cons, prod_cons]
    exact hstep mem_cons_self mem_cons_self hl.1 _
      (ih hl.2 (fun y hy ↦ hbase y (.tail _ hy))
        fun _ _ hy hw hyw ↦ hstep (.tail _ hy) (.tail _ hw) hyw)

end IsChain

variable {ι M : Type*} [Monoid M]

/-- The product of the images of a list is the product of the images of its first `i` entries
times the product of the images of the others. -/
@[to_additive /-- The sum of the images of a list is the sum of the images of its first `i`
entries plus the sum of the images of the others. -/]
theorem prod_map_take_mul_prod_map_drop (f : ι → M) (l : List ι) (i : ℕ) :
    ((l.take i).map f).prod * ((l.drop i).map f).prod = (l.map f).prod := by
  rw [map_take, map_drop, prod_take_mul_prod_drop]

/-- If `f i * g i = 1` for every entry `i` of a list, then the product of the `f i` along the
reversed list times the product of the `g i` along the list is `1`. For `f = g` with values of
square `1`, reversing a product of involutions gives its inverse. -/
@[to_additive /-- If `f i + g i = 0` for every entry `i` of a list, then the sum of the `f i` along
the reversed list plus the sum of the `g i` along the list is `0`. -/]
theorem prod_map_reverse_mul_prod_map {f g : ι → M} {l : List ι} (h : ∀ i ∈ l, f i * g i = 1) :
    (l.reverse.map f).prod * (l.map g).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [reverse_cons, map_append, prod_append, map_cons, prod_cons, map_nil, prod_nil,
      mul_one]
    rw [mul_assoc, ← mul_assoc (f a), h a mem_cons_self, one_mul,
      ih fun i hi ↦ h i (mem_cons_of_mem a hi)]

/-- **Splitting a product of pairwise products.** Along a list, the product of the `f i * g i` is
the product of the `f i` times the product of the `g i`, provided each `g i` commutes with `f j`
for every entry `j` after `i` in the list. -/
theorem prod_map_mul_of_pairwise_commute {l : List ι} {f g : ι → M}
    (hl : l.Pairwise fun i j ↦ Commute (g i) (f j)) :
    (l.map fun i ↦ f i * g i).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [pairwise_cons] at hl
    rw [map_cons, prod_cons, ih hl.2, map_cons, prod_cons, map_cons, prod_cons, mul_assoc,
      mul_assoc, ← mul_assoc (g a), (Commute.list_prod_right _ _ (forall_mem_map.2 hl.1)).eq,
      mul_assoc]

/-- Erasing an entry `a` with `f a = 1` from a list does not change the product of the images
under `f`. -/
theorem prod_map_erase_of_eq_one [DecidableEq ι] (l : List ι) (f : ι → M) {a : ι}
    (ha : f a = 1) : ((l.erase a).map f).prod = (l.map f).prod := by
  by_cases h : a ∈ l
  · obtain ⟨l₁, l₂, -, rfl, he⟩ := exists_erase_eq h
    simp [he, ha]
  · rw [erase_of_not_mem h]

/-- Two orderings of the same entries have the same product of images if every pair of entries whose
relative order differs has commuting images. -/
theorem prod_map_eq_of_perm (f : ι → M) {l l' : List ι} (hp : l.Perm l')
    (h : ∀ x y, [x, y].Sublist l → [y, x].Sublist l' → Commute (f x) (f y)) :
    (l.map f).prod = (l'.map f).prod := by
  induction l generalizing l' with
  | nil => rw [nil_perm.1 hp]
  | cons a t ih =>
    obtain ⟨u, v, rfl⟩ := append_of_mem (hp.subset mem_cons_self)
    have hp' : t.Perm (u ++ v) := (hp.trans perm_middle).cons_inv
    have hcomm : ∀ x ∈ u.map f, Commute (f a) x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      have hyt : y ∈ t := hp'.symm.subset (mem_append_left v hy)
      refine h a y (cons_sublist_cons.2 (singleton_sublist.2 hyt)) ?_
      exact (singleton_sublist.2 hy).append (singleton_sublist.2 mem_cons_self)
    have key : ((u ++ a :: v).map f).prod = f a * ((u ++ v).map f).prod := by
      simp only [map_append, map_cons, prod_append, prod_cons]
      rw [← mul_assoc, ← (Commute.list_prod_right _ _ hcomm).eq, mul_assoc]
    rw [map_cons, prod_cons, key,
      ih hp' fun x y hxy hyx => h x y (hxy.trans (sublist_cons_self a t))
        (hyx.trans ((sublist_cons_self a v).append_left u))]

/-- Along a list whose images under `f` pairwise commute, the product of the `n`-th powers of the
images is the `n`-th power of the product of the images. -/
theorem prod_map_pow_of_pairwise_commute {l : List ι} {f : ι → M}
    (hl : l.Pairwise fun i j ↦ Commute (f i) (f j)) (n : ℕ) :
    (l.map fun i ↦ f i ^ n).prod = (l.map f).prod ^ n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [pairwise_cons] at hl
    rw [map_cons, prod_cons, map_cons, prod_cons, ih hl.2,
      (Commute.list_prod_right _ _ (forall_mem_map.2 hl.1)).mul_pow]

section Modify

variable {β N : Type*} [CommMonoid N]

/-- Replacing the entry `x` at position `j` of a list by `f x` multiplies the product of the
values of `g` by `g (f x) / g x`, in the form `(∏ g (l.modify j f)) * g x = (∏ g l) * g (f x)`. -/
@[to_additive /-- Replacing the entry `x` at position `j` of a list by `f x` changes the sum of
the values of `g` by `g (f x) - g x`, in the form
`∑ g (l.modify j f) + g x = ∑ g l + g (f x)`. -/]
theorem prod_map_modify_mul {l : List β} {j : ℕ} {x : β} (h : l[j]? = some x) (f : β → β)
    (g : β → N) : ((l.modify j f).map g).prod * g x = (l.map g).prod * g (f x) := by
  induction l generalizing j with
  | nil => simp at h
  | cons y l ih =>
    cases j with
    | zero =>
      obtain rfl : y = x := by simpa using h
      simp [mul_comm, mul_left_comm]
    | succ j => simp [mul_assoc, ih (by simpa using h)]

end Modify

section Indexed

variable {α N : Type*} [CommMonoid N]

/-- A position-indexed product over `xs ++ ys` splits into the product over `xs` and the shifted
product over `ys`. -/
@[to_additive /-- A position-indexed sum over `xs ++ ys` splits into the sum over `xs` and the
shifted sum over `ys`. -/]
theorem prod_get_append (xs ys : List α) (f : α → ℕ → N) :
    ∏ i : Fin (xs ++ ys).length, f ((xs ++ ys).get i) i.val =
      (∏ i : Fin xs.length, f (xs.get i) i.val) *
        ∏ j : Fin ys.length, f (ys.get j) (xs.length + j.val) := by
  rw [← (finCongr List.length_append).symm.prod_comp, Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun _ _ ↦ by simp [List.getElem_append_left]
  · exact Finset.prod_congr rfl fun _ _ ↦ by simp [List.getElem_append_right]

/-- A position-indexed product over `List.replicate m a` equals the product over
`Finset.range m`. -/
@[to_additive /-- A position-indexed sum over `List.replicate m a` equals the sum over
`Finset.range m`. -/]
theorem prod_get_replicate (m : ℕ) (a : α) (f : α → ℕ → N) :
    ∏ i : Fin (List.replicate m a).length, f ((List.replicate m a).get i) i.val =
      ∏ r ∈ Finset.range m, f a r := by
  rw [← (finCongr List.length_replicate).symm.prod_comp]
  simp only [List.get_eq_getElem, List.getElem_replicate, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  exact Fin.prod_univ_eq_prod_range (fun r ↦ f a r) m

/-- A position-indexed product over a `flatMap` of replicated blocks along `List.range n` splits
by blocks, with the `r`-th copy of `val j` sitting at index `(∑ k ∈ Finset.range j, d k) + r`. -/
@[to_additive /-- A position-indexed sum over a `flatMap` of replicated blocks along `List.range n`
splits by blocks, with the `r`-th copy of `val j` sitting at index
`(∑ k ∈ Finset.range j, d k) + r`. -/]
theorem prod_get_flatMap_replicate_range (n : ℕ) (d : ℕ → ℕ) (val : ℕ → α) (f : α → ℕ → N) :
    ∏ i : Fin ((List.range n).flatMap fun j ↦ List.replicate (d j) (val j)).length,
        f (((List.range n).flatMap fun j ↦ List.replicate (d j) (val j)).get i) i.val =
      ∏ j ∈ Finset.range n,
        ∏ r ∈ Finset.range (d j), f (val j) ((∑ k ∈ Finset.range j, d k) + r) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty]
    exact Finset.prod_eq_one fun i _ ↦ (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
  | succ m ih =>
    let xs := (List.range m).flatMap fun j ↦ List.replicate (d j) (val j)
    have hflat : (List.range (m + 1)).flatMap (fun j ↦ List.replicate (d j) (val j)) =
        xs ++ List.replicate (d m) (val m) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hsplit := hflat ▸ prod_get_append xs (List.replicate (d m) (val m)) f
    rw [hsplit, ih, Finset.prod_range_succ]
    congr 1
    simpa [xs, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      using prod_get_replicate (d m) (val m) fun x r ↦ f x (xs.length + r)

/-- **Regrouping a position-indexed product along a weakly decreasing list by its entries.** If
`l` is weakly decreasing, the entries `j` with `l[k] ≤ l[j]` are those up to the end of the block
of entries equal to `l[k]`, so `#{j | l[k] ≤ l[j]} - k` runs through `m, m - 1, …, 1` along a
block of `m` entries equal to `a`. Hence the product of the `g l[k] (#{j | l[k] ≤ l[j]} - k)` is
`∏_a ∏_{s < m_a} g a (s + 1)`, where `m_a` is the multiplicity of `a` in `l`. -/
@[to_additive /-- **Regrouping a position-indexed sum along a weakly decreasing list by its
entries.** Along a weakly decreasing list `l`, the sum of the
`g l[k] (#{j | l[k] ≤ l[j]} - k)` is `∑_a ∑_{s < m_a} g a (s + 1)`, where `m_a` is the
multiplicity of `a` in `l`. -/]
theorem SortedGE.prod_countP_sub_eq_prod_count [LinearOrder α] {l : List α}
    (hl : l.SortedGE) (g : α → ℕ → N) :
    ∏ k : Fin l.length, g l[k] (l.countP (l[k] ≤ ·) - k) =
      ∏ a ∈ l.toFinset, ∏ s ∈ Finset.range (l.count a), g a (s + 1) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [sortedGE_cons] at hl
    -- The entries of `t` that are at least `x` are the copies of `x`.
    have hx : t.countP (x ≤ ·) = t.count x := by
      rw [count_eq_countP]
      refine countP_congr fun y hy ↦ ?_
      simp only [decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun h ↦ le_antisymm (hl.1 y hy) h, fun h ↦ h ▸ le_rfl⟩
    -- Every later position also counts the new first entry `x`, which is at least its entry.
    have hstep (k : Fin t.length) :
        g (x :: t)[k.succ] ((x :: t).countP ((x :: t)[k.succ] ≤ ·) - k.succ) =
          g t[k] (t.countP (t[k] ≤ ·) - k) := by
      have hk : t[(k : ℕ)] ≤ x := hl.1 _ (getElem_mem _)
      simp only [Fin.getElem_fin, Fin.val_succ, getElem_cons_succ, countP_cons, hk, decide_true,
        ite_true, Nat.add_sub_add_right]
    refine (Fin.prod_univ_succ (n := t.length) _).trans ?_
    have h0 : (x :: t)[(0 : Fin (t.length + 1))] = x := getElem_cons_zero ..
    rw [Finset.prod_congr rfl fun k _ ↦ hstep k, ih hl.2, h0, countP_cons, hx]
    simp only [le_refl, decide_true, ite_true, Fin.val_zero, Nat.sub_zero]
    -- On the right, the copy of `x` added at the front contributes the last factor of its block.
    simp_rw [toFinset_cons, count_cons, Finset.prod_range_add, Finset.prod_mul_distrib]
    rw [Finset.prod_subset (Finset.subset_insert x t.toFinset) fun a _ ha ↦ by
      rw [count_eq_zero_of_not_mem (mt mem_toFinset.2 ha), Finset.prod_range_zero], mul_comm]
    congr 1
    have h (a : α) : ∏ s ∈ Finset.range (if x = a then 1 else 0), g a (t.count a + s + 1) =
        if x = a then g a (t.count a + 1) else 1 := by
      split_ifs <;> simp
    simp [h]

end Indexed

section Telescope

variable {G : Type*} [CommGroup G]

/-- The quotients of consecutive entries of the list `a :: l` closed up by an end point `b`
telescope: their product is `b / a`. -/
@[to_additive /-- The differences of consecutive entries of the list `a :: l` closed up by an end
point `b` telescope: they sum to `b - a`. -/]
theorem prod_zipWith_div_append_singleton_cons (a b : G) (l : List G) :
    (zipWith (· / ·) (l ++ [b]) (a :: l)).prod = b / a := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    rw [cons_append, zipWith_cons_cons, prod_cons, ih c, mul_comm, div_mul_div_cancel]

/-- The quotients of a function's values along consecutive pairs telescope to the quotient
of its values at the last and first entries. -/
@[to_additive
  /-- The differences of a function's values along consecutive pairs telescope to the difference
  between its values at the last and first entries. -/]
theorem prod_consecutivePairs_div_eq_div {α : Type*} (f : α → G)
    {l : List α} {a b : α} (ha : l.head? = some a) (hb : l.getLast? = some b) :
    (l.consecutivePairs.map (fun e => f e.2 / f e.1)).prod = f b / f a := by
  induction l generalizing a b with
  | nil => simp at ha
  | cons x l ih =>
    have hxa : x = a := by simpa using ha
    subst x
    cases l with
    | nil =>
      have hab : a = b := by simpa using hb
      subst b
      simp [consecutivePairs]
    | cons c t =>
      have hlast : (c :: t).getLast? = some b := by simpa using hb
      rw [consecutivePairs_cons_cons, map_cons, prod_cons,
        ih (a := c) (b := b) (by simp) hlast, mul_comm, div_mul_div_cancel]

end Telescope

section OfFn

variable {M : Type*} [Monoid M]

/-- **The ordered product of a tuple splits** after its first `k` entries:
`(b₀ ⋯ bₖ₋₁) (bₖ ⋯ bₙ₋₁) = b₀ ⋯ bₙ₋₁`. -/
theorem prod_ofFn_mul_prod_ofFn {n k : ℕ} (hk : k ≤ n) (b : Fin n → M) :
    (ofFn fun l : Fin k => b ⟨l, by omega⟩).prod *
        (ofFn fun l : Fin (n - k) => b ⟨k + l, by omega⟩).prod = (ofFn b).prod := by
  rw [← prod_take_mul_prod_drop (ofFn b) k]
  congr 2 <;> apply ext_getElem <;> simp [hk]

/-- **Solving the recurrence `s (n + 1) = s n * f n`.** After time `n` the sequence is its value
at `n` times the ordered product of the next `d` terms: `s (n + d) = s n (fₙ ⋯ fₙ₊d₋₁)`. -/
@[to_additive /-- **Solving the recurrence `s (n + 1) = s n + f n`.** After time `n` the sequence
is its value at `n` plus the ordered sum of the next `d` terms. -/]
theorem eq_mul_prod_ofFn_of_succ {s f : ℕ → M} (h : ∀ n, s (n + 1) = s n * f n) (n d : ℕ) :
    s (n + d) = s n * (ofFn fun i : Fin d ↦ f (n + i)).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, h, ih, prod_ofFn_val_succ fun i ↦ f (n + i), mul_assoc]

/-- The ordered product of the entries `bᵢ, …, bⱼ₋₁` of a tuple is the product of the window
`((ofFn b).drop i).take (j - i)` of its list. -/
theorem prod_ofFn_eq_prod_take_drop_ofFn {n : ℕ} (b : Fin n → M) {i j : ℕ} (h : j ≤ n) :
    (ofFn fun l : Fin (j - i) => b ⟨i + l, by have := l.isLt; omega⟩).prod =
      (((ofFn b).drop i).take (j - i)).prod := by
  congr 1
  apply ext_getElem
  · simp only [length_ofFn, length_take, length_drop]
    omega
  · intro m h₁ h₂
    simp

/-- **The ordered product along a nondecreasing cut of a list.** If `x₀ ≤ x₁ ≤ ⋯ ≤ x_k`, the
ordered product, over the blocks of the cut, of the products of the windows of `l` from `xₜ` to
`xₜ₊₁` is the product of the window from `x₀` to `x_k`. -/
theorem prod_ofFn_prod_take_drop (l : List M) :
    ∀ {k : ℕ} (x : Fin (k + 1) → ℕ), (∀ t : Fin k, x t.castSucc ≤ x t.succ) →
      (ofFn fun t : Fin k =>
          ((l.drop (x t.castSucc)).take (x t.succ - x t.castSucc)).prod).prod =
        ((l.drop (x 0)).take (x (Fin.last k) - x 0)).prod
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    rw [ofFn_succ', prod_concat]
    have ih := prod_ofFn_prod_take_drop l (k := k) (fun t => x t.castSucc)
      (fun t => by simpa using hx t.castSucc)
    simp only [Fin.castSucc_zero] at ih
    simp only [Fin.succ_castSucc, ih, Fin.succ_last, ← prod_append]
    -- The two windows are consecutive.
    have hlast := hx (Fin.last k)
    rw [Fin.succ_last] at hlast
    rw [take_drop_append_take_drop l (Fin.monotone_iff_le_succ.mpr hx (Fin.zero_le _)) hlast]

/-- **The ordered product along a cut.** If `0 = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = n` cuts `b₀, …, bₙ₋₁` into
the consecutive, possibly empty, blocks `b_{xₜ}, …, b_{xₜ₊₁ - 1}`, the ordered product of the
ordered products of the blocks is `b₀ ⋯ bₙ₋₁`. -/
theorem prod_ofFn_prod_ofFn_blocks {n k : ℕ} (b : Fin n → M) (x : Fin (k + 1) → Fin (n + 1))
    (hx : ∀ t : Fin k, x t.castSucc ≤ x t.succ) (h₀ : x 0 = 0) (hk : x (Fin.last k) = Fin.last n) :
    (ofFn fun t : Fin k => (ofFn fun l : Fin ((x t.succ : ℕ) - x t.castSucc) =>
        b ⟨x t.castSucc + l, by have := (x t.succ).isLt; have := l.isLt; omega⟩).prod).prod =
      (ofFn b).prod := by
  simp only [fun t : Fin k => prod_ofFn_eq_prod_take_drop_ofFn b (i := x t.castSucc)
    (Nat.lt_succ_iff.mp (x t.succ).isLt)]
  rw [prod_ofFn_prod_take_drop _ (fun t => (x t : ℕ)) fun t => hx t, h₀, hk]
  simp [take_of_length_le]

/-- **Contracting two adjacent entries does not change the ordered product**:
`b₀ ⋯ (bₗ bₗ₊₁) ⋯ bₙ = b₀ ⋯ bₙ`. This is `Fin.partialProd_contractNth_castSucc` for the final
partial products. -/
@[simp]
theorem prod_ofFn_contractNth {n : ℕ} (b : Fin (n + 1) → M) (l : Fin n) :
    (ofFn (Fin.contractNth l.castSucc (· * ·) b)).prod = (ofFn b).prod := by
  rw [← Fin.partialProd_last_eq_prod_ofFn, ← Fin.partialProd_last_eq_prod_ofFn,
    Fin.partialProd_contractNth_castSucc]

/-- **Multiplying the last entry of a tuple on the right** multiplies its ordered product on the
right: `b₀ ⋯ bₙ₋₁ (bₙ e) = (b₀ ⋯ bₙ) e`. -/
theorem prod_ofFn_update_last_mul {n : ℕ} (b : Fin (n + 1) → M) (e : M) :
    (ofFn (Function.update b (Fin.last n) (b (Fin.last n) * e))).prod = (ofFn b).prod * e := by
  rw [ofFn_succ', ofFn_succ' b, prod_concat, prod_concat, Function.update_self, ← mul_assoc]
  simp only [ne_eq, Fin.castSucc_ne_last, not_false_eq_true, Function.update_of_ne]

/-- The ordered product of a tuple `(g₀, c, …, c, gₙ₊₁)`, with `n` middle entries equal to `c`,
is `g₀ cⁿ gₙ₊₁`. -/
@[to_additive /-- The sum of a tuple `(g₀, c, …, c, gₙ₊₁)`, with `n` middle entries equal to `c`,
is `g₀ + n • c + gₙ₊₁`. -/]
theorem prod_ofFn_eq_mul_pow_mul {n : ℕ} {g : Fin (n + 2) → M} {c : M}
    (hmid : ∀ l : Fin n, g l.succ.castSucc = c) :
    (ofFn g).prod = g 0 * c ^ n * g (Fin.last (n + 1)) := by
  rw [ofFn_succ, ofFn_succ', prod_cons, prod_concat]
  simp only [Fin.succ_castSucc, hmid, ofFn_const, prod_replicate, Fin.succ_last]
  rw [mul_assoc]

/-- **Collecting powers of a commuting element.** If `z` commutes with every `xᵢ`, the ordered
product of the `z ^ mᵢ * xᵢ` is `z ^ (m₀ + ⋯ + mₙ₋₁)` times the ordered product of the `xᵢ`. -/
theorem prod_ofFn_zpow_mul {G : Type*} [Group G] {n : ℕ} {z : G} {x : Fin n → G}
    (hx : ∀ i, Commute (x i) z) (m : Fin n → ℤ) :
    (ofFn fun i ↦ z ^ m i * x i).prod = z ^ (∑ i, m i) * (ofFn x).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ofFn_succ, prod_cons, ih (fun i ↦ hx i.succ), Fin.sum_univ_succ, zpow_add,
      mul_assoc]
    rw [← mul_assoc (x 0), ((hx 0).zpow_right _).eq, mul_assoc]

/-- **Conjugating factors telescope.** In a group, the ordered product of the
`u i * h i * (u (i + 1))⁻¹` is `u 0 * h 0 ⋯ h (n - 1) * (u n)⁻¹`: each `u (i + 1)⁻¹` cancels the
`u (i + 1)` that begins the next factor. -/
theorem prod_ofFn_mul_mul_inv {G : Type*} [Group G] {n : ℕ} (u : Fin (n + 1) → G)
    (h : Fin n → G) :
    (ofFn fun i ↦ u i.castSucc * h i * (u i.succ)⁻¹).prod =
      u 0 * (ofFn h).prod * (u (Fin.last n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun j ↦ u j.succ) (fun i ↦ h i.succ)
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.succ_zero_eq_one] at this
    rw [ofFn_succ, prod_cons, Fin.castSucc_zero, Fin.succ_zero_eq_one, this,
      ofFn_succ (f := h), prod_cons]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- If the two routes through each cell of a rectangular grid give the same product,
then the two routes along its boundary also give the same product. The first edge of
each route is the rightmost factor. -/
theorem prod_reverse_ofFn_grid_eq {G : Type*} [Monoid G] {m n : ℕ}
    (horizontal : Fin m → Fin (n + 1) → G) (vertical : Fin (m + 1) → Fin n → G)
    (hcell : ∀ a b, vertical a.succ b * horizontal a b.castSucc =
      horizontal a b.succ * vertical a.castSucc b) :
    (ofFn (vertical (Fin.last m))).reverse.prod * (ofFn (horizontal · 0)).reverse.prod =
      (ofFn (horizontal · (Fin.last n))).reverse.prod * (ofFn (vertical 0)).reverse.prod := by
  let prefixProd {l : ℕ} (u : Fin l → G) (k : ℕ) (hk : k ≤ l) :=
    (ofFn (fun a : Fin k => u (Fin.castLE hk a))).reverse.prod
  have prefixProd_succ {l : ℕ} (u : Fin l → G) (k : ℕ) (hk : k + 1 ≤ l) :
      prefixProd u (k + 1) hk =
        u ⟨k, Nat.lt_of_succ_le hk⟩ * prefixProd u k (Nat.le_of_succ_le hk) := by
    have hlast : Fin.castLE hk (Fin.last k) = (⟨k, Nat.lt_of_succ_le hk⟩ : Fin l) :=
      Fin.ext (by simp)
    simp only [prefixProd, ofFn_succ', concat_eq_append, reverse_concat, prod_cons,
      hlast, Fin.castLE_castSucc]
  let row (b : Fin (n + 1)) (k : ℕ) (hk : k ≤ m) := prefixProd (horizontal · b) k hk
  let col (a : Fin (m + 1)) (k : ℕ) (hk : k ≤ n) := prefixProd (vertical a) k hk
  have row_succ (b) (k) (hk : k + 1 ≤ m) :
      row b (k + 1) hk = horizontal ⟨k, by omega⟩ b * row b k (by omega) :=
    prefixProd_succ (horizontal · b) k hk
  have col_succ (a) (k) (hk : k + 1 ≤ n) :
      col a (k + 1) hk = vertical a ⟨k, by omega⟩ * col a k (by omega) :=
    prefixProd_succ (vertical a) k hk
  -- Slide a vertical edge along a horizontal row.
  have hrow (b : Fin n) (k : ℕ) (hk : k ≤ m) :
      vertical ⟨k, by omega⟩ b * row b.castSucc k hk =
        row b.succ k hk * vertical 0 b := by
    induction k with
    | zero => simp [row, prefixProd]
    | succ k ih =>
      have hc : vertical ⟨k + 1, by omega⟩ b * horizontal ⟨k, by omega⟩ b.castSucc =
          horizontal ⟨k, by omega⟩ b.succ * vertical ⟨k, by omega⟩ b := hcell ⟨k, by omega⟩ b
      rw [row_succ, row_succ, ← mul_assoc, hc, mul_assoc, ih (by omega), mul_assoc]
  -- Slide the bottom row through successive vertical edges.
  have hrect (k : ℕ) (hk : k ≤ n) :
      col (Fin.last m) k hk * row 0 m (Nat.le_refl _) =
        row ⟨k, by omega⟩ m (Nat.le_refl _) * col 0 k hk := by
    induction k with
    | zero => simp [col, prefixProd]
    | succ k ih =>
      have hs : vertical (Fin.last m) ⟨k, by omega⟩ * row ⟨k, by omega⟩ m (Nat.le_refl _) =
          row ⟨k + 1, by omega⟩ m (Nat.le_refl _) * vertical 0 ⟨k, by omega⟩ :=
        hrow ⟨k, by omega⟩ m (Nat.le_refl _)
      rw [col_succ, col_succ, mul_assoc, ih (by omega), ← mul_assoc, hs, mul_assoc]
  simpa [row, col, prefixProd, Fin.last] using hrect n (Nat.le_refl _)

/-- **The ordered product of a tuple takes every value equally often** in a finite group: the sum
of `f (g₀ ⋯ gₘ)` over all tuples `g : Fin (m + 1) → G` is `|G| ^ m` times the sum of `f`, as
`g₁, …, gₘ` can be chosen freely and then `g₀` is determined by the product. -/
theorem sum_comp_prod_ofFn {G A : Type*} [Group G] [Fintype G] [AddCommMonoid A] {m : ℕ}
    (f : G → A) :
    ∑ g : Fin (m + 1) → G, f (ofFn g).prod = Fintype.card G ^ m • ∑ g, f g := by
  classical
  let e : G × (Fin m → G) ≃ (Fin (m + 1) → G) :=
    (Equiv.prodCongrLeft fun g ↦ Equiv.mulRight (ofFn g).prod⁻¹).trans
      (Fin.consEquiv fun _ ↦ G)
  rw [← e.sum_comp]
  simp [e, Fintype.sum_prod_type_right]

end OfFn

section PairProd

variable {α M : Type*} [Mul M] [One M]

/-- The product of `c x y` over all pairs of positions in a list with `x` preceding `y`,
ordered first by the position of `x` and then by that of `y`. -/
def pairProd (c : α → α → M) : List α → M
  | [] => 1
  | x :: xs => (xs.map (c x)).prod * pairProd c xs

@[simp] theorem pairProd_nil (c : α → α → M) : ([] : List α).pairProd c = 1 := (rfl)

@[simp] theorem pairProd_cons (c : α → α → M) (x : α) (xs : List α) :
    (x :: xs).pairProd c = (xs.map (c x)).prod * xs.pairProd c := (rfl)

/-- A monoid homomorphism maps the product of `c x y` over the ordered pairs of positions of a list
to the product of the images. -/
theorem _root_.TauCeti.map_list_pairProd {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) (c : α → α → M) (w : List α) :
    f (w.pairProd c) = w.pairProd fun x y => f (c x y) := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih, map_list_prod, Function.comp_def]

/-- The pair product of concatenated lists is the product of the two internal pair products
and the product over all pairs with the first entry in the left list and the second in the
right list. -/
theorem pairProd_append {N : Type*} [CommMonoid N] (c : α → α → N) (u v : List α) :
    (u ++ v).pairProd c = u.pairProd c * v.pairProd c *
      ∏ i : Fin u.length, ∏ j : Fin v.length, c u[i] v[j] := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.cons_append, pairProd_cons, List.map_append, List.prod_append, ih,
      List.length_cons, Fin.prod_univ_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    rw [Fin.prod_univ_fun_getElem v (c x)]
    ac_rfl

/-- Permuting a list preserves its pair product in a commutative monoid when the weight is
symmetric on pairs of entries in the list. -/
theorem Perm.pairProd_eq {N : Type*} [CommMonoid N] {c : α → α → N} {xs ys : List α}
    (h : xs.Perm ys) (hc : xs.Pairwise fun x y => c x y = c y x) :
    xs.pairProd c = ys.pairProd c := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [pairProd_cons, pairProd_cons, ih (pairwise_cons.mp hc).2, (h.map (c x)).prod_eq]
  | swap x y xs =>
    have hxy := (pairwise_cons.mp hc).1 x mem_cons_self
    simp only [pairProd_cons, List.map_cons, List.prod_cons, hxy]
    ac_rfl
  | trans h _ ih ih' => exact (ih hc).trans (ih' (hc.perm h fun hxy => hxy.symm))

/-- Expresses the pair product as a product over all increasing pairs of indices. -/
theorem pairProd_eq_prod_prod_Ioi {N : Type*} [CommMonoid N] (c : α → α → N) (w : List α) :
    w.pairProd c = ∏ i : Fin w.length, ∏ j ∈ Finset.Ioi i, c w[i] w[j] := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [pairProd_cons, ih]
    simp only [length_cons]
    rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    simp only [Fin.prod_Ioi_succ]
    exact congrArg (· * _) (Fin.prod_univ_fun_getElem w (c x)).symm

/-- Reordering a product of the factors `κ i * a i` moves the `κ` factors before the `a` factors.
If crossing `a i` past `κ j` for each pair of positions with `i` before `j` contributes
the scalar `c i j`, the total scalar is the pair product. -/
theorem prod_map_mul_of_mul_eq_smul_mul {R A : Type*} [Monoid R] [Monoid A]
    [MulAction R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {a κ : α → A} {c : α → α → R}
    (w : List α) (haκ : w.Pairwise fun i j => a i * κ j = c i j • (κ j * a i)) :
    (w.map fun i => κ i * a i).prod = w.pairProd c • ((w.map κ).prod * (w.map a).prod) := by
  have move (i : α) (v : List α) (hv : ∀ j ∈ v, a i * κ j = c i j • (κ j * a i)) :
      a i * (v.map κ).prod = (v.map (c i)).prod • ((v.map κ).prod * a i) := by
    induction v with
    | nil => simp
    | cons j v ih =>
      simpa only [List.map_cons, List.prod_cons] using
        TauCeti.mul_mul_eq_smul_of_mul_eq_smul_right (hv j mem_cons_self)
          (ih fun k hk => hv k (mem_cons_of_mem j hk))
  induction w with
  | nil => simp
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := pairwise_cons.mp haκ
    simp only [List.map_cons, List.prod_cons, ih hw, pairProd_cons]
    rw [← mul_smul_comm (w.pairProd c), ← mul_assoc, mul_assoc (κ i), move i w hi,
      mul_smul_comm _ (κ i), smul_mul_smul_comm]
    simp only [mul_assoc]

end PairProd

end List

namespace MonoidHom

variable {M : Type*} [Monoid M]

/-- For a monoid endomorphism `σ`, the right fold `x₀ * σ (x₁ * σ (x₂ * ⋯))` of a tuple `x` is the
ordered product of the terms `σ^[i] (x i)`. -/
theorem foldr_ofFn_mul_map (σ : M →* M) {n : ℕ} (x : Fin n → M) :
    (List.ofFn x).foldr (fun y acc ↦ y * σ acc) 1 =
      (List.ofFn fun i : Fin n ↦ (⇑σ)^[(i : ℕ)] (x i)).prod := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.foldr_nil, List.prod_nil]
  | succ n ih =>
    simp only [List.ofFn_succ, List.foldr_cons, List.prod_cons]
    rw [ih, map_list_prod, List.map_ofFn]
    simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ, Function.comp_def,
      Function.iterate_succ_apply']

/-- For a monoid endomorphism `σ` and a tuple `x : Fin n → M`, there are elements `T k` with
`T 0` the ordered product of the `σ^[i] (x i)`, `T j = x j * σ (T (j + 1))` for each `j < n`, and
`T n = 1`. -/
theorem exists_ofFn_tail_mul_map (σ : M →* M) {n : ℕ} (x : Fin n → M) :
    ∃ T : ℕ → M, T 0 = (List.ofFn fun i : Fin n ↦ (⇑σ)^[(i : ℕ)] (x i)).prod ∧
      (∀ j : Fin n, T j = x j * σ (T ((j : ℕ) + 1))) ∧ T n = 1 := by
  refine ⟨fun k ↦ ((List.ofFn x).drop k).foldr (fun y acc ↦ y * σ acc) 1, ?_, ?_, ?_⟩
  · simpa only [List.drop_zero] using σ.foldr_ofFn_mul_map x
  · intro j
    have hj : (j : ℕ) < (List.ofFn x).length := by rw [List.length_ofFn]; exact j.isLt
    simp only [List.drop_eq_getElem_cons hj, List.foldr_cons, List.getElem_ofFn, Fin.eta]
  · have h : (List.ofFn x).drop n = [] := List.drop_eq_nil_of_le (Nat.le_of_eq List.length_ofFn)
    simp only [h, List.foldr_nil]

end MonoidHom

namespace Prod

variable {M N : Type*} [Mul M] [One M] [Mul N] [One N]

/-- The first component of a product along a list of pairs is the product of the first
components. -/
@[to_additive (attr := simp) /-- The first component of a sum along a list of pairs is the sum of
the first components. -/]
theorem fst_list_prod (l : List (M × N)) : l.prod.1 = (l.map Prod.fst).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.prod_cons, fst_mul, ih, List.map_cons, List.prod_cons]

/-- The second component of a product along a list of pairs is the product of the second
components. -/
@[to_additive (attr := simp) /-- The second component of a sum along a list of pairs is the sum of
the second components. -/]
theorem snd_list_prod (l : List (M × N)) : l.prod.2 = (l.map Prod.snd).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.prod_cons, snd_mul, ih, List.map_cons, List.prod_cons]

end Prod

namespace Units

/-- The value of a product of units along a list is the product of their values. -/
theorem val_list_prod_map {ι M : Type*} [Monoid M] (l : List ι) (f : ι → Mˣ) :
    ((l.map f).prod : M) = (l.map fun j ↦ (f j : M)).prod := by
  simp only [← Units.coeHom_apply, map_list_prod, List.map_map, Function.comp_def]

end Units
