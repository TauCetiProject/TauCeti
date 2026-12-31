/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Data.List.Sort
public import TauCeti.Data.List.Zip
public import TauCeti.Order.Shuffle
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Chain
import Mathlib.Order.Interval.Finset.Fin

/-!
# Sorting finsets

Sorting the finset `{a, b}` of two distinct elements with `r a b` gives the list `[a, b]`, and
sorting `s.erase a` gives the sorted list of `s` with `a` erased.

For a map `f` that is monotone on a finset `s` of a linear order, the points of `s` sorted in
increasing order are the concatenation, over the values `y` of `f` on `s` in increasing order, of
the sorted fibres `{x ∈ s | f x = y}`. Consequently the ordered product of a word along `s` is the
ordered product, over the values of `f` on `s`, of the ordered products along the fibres.

The sorted list of `s` starts with the least element of `s` and ends with the greatest one
(`Finset.head?_sort`, `Finset.getLast?_sort`).

Consecutive entries of the sorted list of `s` are the pairs of positions of `s` with no position of
`s` strictly between them, so a chain condition on the sorted list is a condition on such adjacent
pairs.

The `m`-th element of a finset `s` in increasing order, `s.orderEmbOfFin h m`, has exactly `m`
elements of `s` below it.

For a finset `s` of `k` elements of a linear order, the increasing pairs with both endpoints in `s`
are the images of the increasing pairs of `Fin k` under the increasing enumeration of `s`
(`Finset.mem_map_prodMap_orderEmbOfFin_iff`). This restricts a function of the entries `i < j` of
a matrix to a principal minor.

Deleting the elements of a finset `S` of `Fin n` and renumbering the remaining ones in increasing
order renumbers the positions `0, …, n` by `Finset.collapse S`, the number of remaining elements
in front of a position. It is monotone, increases by one exactly when passing a remaining element,
and is inverse to the increasing enumeration `Sᶜ.orderEmbOfFin` of the remaining elements
(`Finset.collapse_orderEmbOfFin`, `Finset.orderEmbOfFin_collapse`).

Mapping the sorted list of `s` along an embedding that is strictly antitone on `s` gives the
sorted list of the image in reversed order; in particular, sorting the points of a finset of
`Fin n` moved along the reversal `Fin.rev` reverses the list of their images.

Moving the points of a finset `B` of `Fin n` along the rotation `finRotate n` (`i ↦ i + 1`, the
last position going to `0`) commutes with sorting up to a cyclic rotation of the list.

The `i`-th smallest element of `s` has exactly `i` elements of `s` below it, and it satisfies a
predicate closed under passing to smaller elements exactly when more than `i` elements of `s` do.
For a finset of `Fin n`, its value is at least `i`.

Removing the position of `i` from the increasing enumeration of `s` gives the increasing
enumeration of `s.erase i`. A product (or sum) over all but one index of the increasing
enumeration of `s` is the product (or sum) over `s` with the corresponding element erased
(`Finset.prod_erase_orderEmbOfFin`, `Finset.sum_erase_orderEmbOfFin`).

Every nonempty finset can be listed by a monotone sequence strictly increasing through its first
`card` entries, starting at its minimum and reaching its maximum at index `card - 1`
(`Finset.exists_strictMonoOn_Iic_surj`). A finset of elements at most `t` is
enumerated in the same way by a monotone sequence with values in `insert t F` which reaches `t`
after listing `F` (`Finset.exists_monotone_enum_insert_of_subset_Iic`).

If every element of `I` is at most `s ≤ t`, the sequence `⊥`, the elements of `I` in increasing
order, `s`, then constantly `t`, is monotone in `ℕ`, `Finset.monotone_bot_orderEmbOfFin_snoc`.

The differences of consecutive elements of the sorted list of a finset `s`, closed up by a value
`c`, form the image of `s` under any map giving the distance to the next element of `s`, and the
distance to `c` from the largest element
(`Finset.coe_zipWith_sub_sort_tail_append_singleton_eq_map`).

In a linear order, the sorted list of `T` splits at any `a` into the sorted elements below `a`
followed by the sorted elements at least `a` (`Finset.sort_eq_sort_filter_lt_append`); when
`a ∈ T`, the latter list is `a` followed by the sorted elements above `a`
(`Finset.sort_filter_le_eq_cons`), and if `b > a` is the next element of `T` after `a`, the
elements above `a` are those at least `b` (`Finset.filter_lt_eq_filter_le`).

Sorting the interval `[a, b)` of natural numbers lists `a, a + 1, …, b - 1`, `Nat.sort_Ico`.

For a type `α` whose lexicographic synonym `Lex α` is linearly ordered, such as functions
`Fin N → ℕ` or finitely supported functions `σ →₀ ℕ` over a linearly ordered `σ`, a finset
`s : Finset α` is enumerated by `Fin s.card` in increasing lexicographic order:
`Finset.lexEquivOfFin s`. It is the only enumeration of `s` increasing for the lexicographic order
(`Finset.strictMono_lexEquivOfFin`, `Finset.lexEquivOfFin_unique`).

For finite sets `s ⊆ u` in a linear order, `Finset.orderEmbOfFinSubset` sends the position of an
element in the increasing enumeration of `s` to its position in the increasing enumeration of
`u` (`Finset.orderEmbOfFin_orderEmbOfFinSubset`). A position of `u` is selected exactly when its
entry lies in `s` (`Finset.exists_orderEmbOfFinSubset_eq_iff`), and these maps compose along
nested subsets. Two disjoint subsets covering `u` occupy complementary positions, so their two
maps form a shuffle of the positions of `u` (`Finset.isShuffle_orderEmbOfFinSubset`); the two
subsets then have union `u`. Families indexed by the positions of the two subsets combine into
one family indexed by the positions of `u` through `TauCeti.IsShuffle.sumElim_bijective` and
`Function.Bijective.sumElimCases`, as the retained and inserted steps of a refined flag do. For
subsets in `Set.powersetCard`, the two maps are the restrictions of
`Set.powersetCard.permOfDisjoint` (`Set.powersetCard.permOfDisjoint_castAdd` and
`Set.powersetCard.permOfDisjoint_natAdd`).

The support-enlargement and adjacent-swap ordered-product lemmas are adapted from
`Mei/Algebra/BigOperators/Group/Finset/Ordered.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0), originally authored by Codex.

`Finset.orderEmbOfFinSubset` and `Finset.isShuffle_orderEmbOfFinSubset` are adapted from the
enumeration of retained steps in Richard Eager's unpublished Lean formalization of Grassmannians
(`Grassmannians.Refinement.Enumeration`).
-/

public section

namespace Finset

variable {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r]
  [Std.Total r] [DecidableEq α]

/-- Sorting a two-element finset `{a, b}` with `r a b` lists `a` before `b`. -/
theorem sort_pair {a b : α} (hab : r a b) (hne : a ≠ b) : sort {a, b} r = [a, b] := by
  rw [sort_insert r (fun c hc => mem_singleton.1 hc ▸ hab) (notMem_singleton.2 hne),
    sort_singleton]

/-- Sorting `s.erase a` erases `a` from the sorted list of `s`. -/
theorem sort_erase (s : Finset α) (a : α) : sort (s.erase a) r = (sort s r).erase a :=
  List.Perm.eq_of_pairwise' (pairwise_sort _ r) ((pairwise_sort s r).erase a) <|
    Multiset.coe_eq_coe.1 <| by rw [sort_eq, erase_val, ← Multiset.coe_erase, sort_eq]

section LinearOrder

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α} {f : α → β}

/-- A nonempty finset in a linear order has a monotone enumeration, strictly increasing on
`Set.Iic (d.card - 1)`. Its image on that segment is exactly the finset, and its first and last
entries are the minimum and maximum. -/
theorem exists_strictMonoOn_Iic_surj (d : Finset α) (hd : d.Nonempty) :
    ∃ τ : ℕ → α, Monotone τ ∧ StrictMonoOn τ (Set.Iic (d.card - 1)) ∧
      (∀ j, τ j ∈ d) ∧ τ '' Set.Iic (d.card - 1) = (d : Set α) ∧
      τ 0 = d.min' hd ∧ τ (d.card - 1) = d.max' hd := by
  classical
  have hcard : 0 < d.card := card_pos.mpr hd
  -- Freeze the increasing enumeration after its last entry.
  let τ : ℕ → α := fun j ↦ d.orderEmbOfFin rfl ⟨min j (d.card - 1), by omega⟩
  have hτj (j : ℕ) (hj : j ≤ d.card - 1) :
      τ j = d.orderEmbOfFin rfl ⟨j, by omega⟩ := by
    simp only [τ, min_eq_left hj]
  refine ⟨τ, ?_, ?_, fun j ↦ orderEmbOfFin_mem d rfl _, ?_, ?_, ?_⟩
  · exact fun i j hij ↦ (d.orderEmbOfFin rfl).monotone (min_le_min_right _ hij)
  · intro i hi j hj hij
    rw [hτj i hi, hτj j hj]
    exact (d.orderEmbOfFin rfl).strictMono hij
  · apply Set.Subset.antisymm
    · rintro _ ⟨j, _, rfl⟩
      exact orderEmbOfFin_mem d rfl _
    · intro x hx
      obtain ⟨j, rfl⟩ := (range_orderEmbOfFin d rfl).symm ▸ hx
      refine ⟨j.val, Nat.le_sub_one_of_lt j.isLt, ?_⟩
      exact hτj j.val (Nat.le_sub_one_of_lt j.isLt)
  · rw [hτj 0 (Nat.zero_le _), orderEmbOfFin_zero rfl hcard]
  · rw [hτj _ le_rfl, orderEmbOfFin_last rfl hcard]

/-- A finset `F` of elements at most `t` is enumerated by a monotone sequence which takes its values
in `insert t F`, lists every element of `F` before index `N`, and is equal to `t` at index `N`. -/
theorem exists_monotone_enum_insert_of_subset_Iic (F : Finset α) {t : α}
    (hF : ↑F ⊆ Set.Iic t) :
    ∃ (s : ℕ → α) (N : ℕ), Monotone s ∧ (∀ k, s k ∈ insert t (F : Set α)) ∧ s N = t ∧
      ∀ x ∈ F, ∃ k < N, s k = x := by
  classical
  obtain ⟨s, hs, -, hsd, hsurj, -, -⟩ :=
    (insert t F).exists_strictMonoOn_Iic_surj (insert_nonempty _ _)
  have hle (k : ℕ) : s k ≤ t := by
    rcases mem_insert.1 (hsd k) with h | h
    · exact h.le
    · exact hF h
  have hex (x : α) (hx : x ∈ insert t F) : ∃ k ≤ (insert t F).card - 1, s k = x := by
    simpa using hsurj.superset (mem_coe.2 hx)
  obtain ⟨n, hn, hnt⟩ := hex t (mem_insert_self _ _)
  refine ⟨s, (insert t F).card - 1 + 1, hs, fun k ↦ by simpa using hsd k,
    (hle _).antisymm (hnt.symm.le.trans (hs (hn.trans (Nat.le_succ _)))), fun x hx ↦ ?_⟩
  obtain ⟨k, hk, hkx⟩ := hex x (mem_insert_of_mem hx)
  exact ⟨k, Nat.lt_succ_of_le hk, hkx⟩

/-- Collapsing `j` onto its predecessor `i` in `s` is monotone on `s`, identifies only
`i` and `j`, and strictly decreases the cardinality of the image of `s`. -/
theorem collapse_adjacent_spec {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i < j)
    (hadj : ∀ z ∈ s, z ≤ i ∨ j ≤ z) :
    MonotoneOn (fun z => if z = j then i else z) s ∧
      (∀ {u v}, (if u = j then i else u) = (if v = j then i else v) → u ≠ v →
        (u = i ∨ u = j) ∧ (v = i ∨ v = j)) ∧
      #(s.image fun z => if z = j then i else z) < #s :=
  ⟨fun z hz w _ hzw => by grind [hadj z hz], fun huv hne => by grind,
    card_image_le.lt_of_ne fun h => hij.ne (card_image_iff.1 h hi hj (by simp))⟩

/-- For a map `f` that is monotone on `s`, listing the values of `f` on `s` in increasing order and
replacing each value `y` by the increasing list of the points of `s` over `y` lists `s` in
increasing order. -/
theorem flatten_map_sort_filter_eq_sort (hf : MonotoneOn f s) :
    ((s.image f).sort.map fun y => {x ∈ s | f x = y}.sort).flatten = s.sort := by
  refine List.SortedLT.eq_of_mem_iff ?_ (sortedLT_sort s) fun x => ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_flatten, List.pairwise_map]
    refine ⟨fun l hl => ?_, (sortedLT_sort _).pairwise.imp fun {y z} hyz x hx w hw => ?_⟩
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hl
      exact (sortedLT_sort _).pairwise
    · rw [mem_sort, mem_filter] at hx hw
      exact hf.reflect_lt hx.1 hw.1 (hx.2 ▸ hw.2 ▸ hyz)
  · rw [mem_sort, List.mem_flatten]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨y, -, rfl⟩, hx⟩
      exact (mem_filter.1 ((mem_sort _).1 hx)).1
    · intro hx
      exact ⟨_, ⟨f x, (mem_sort _).2 (mem_image_of_mem f hx), rfl⟩,
        (mem_sort _).2 (mem_filter.2 ⟨hx, rfl⟩)⟩

/-- For a map `f` that is monotone on `s`, the product of a word `a` along `s` in increasing order
is the product, over the values `y` of `f` on `s` in increasing order, of the products of `a` along
the fibres `{x ∈ s | f x = y}` in increasing order. -/
theorem prod_map_sort_eq_prod_map_sort_image {M : Type*} [Monoid M] (hf : MonotoneOn f s)
    (a : α → M) :
    (s.sort.map a).prod =
      ((s.image f).sort.map fun y => ({x ∈ s | f x = y}.sort.map a).prod).prod := by
  rw [← flatten_map_sort_filter_eq_sort hf, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_map, Function.comp_def, Function.comp_def]

section OrderedProduct

variable {ι M : Type*} [LinearOrder ι] [Monoid M]

/-- Enlarging an ordered index set by identity factors preserves the product. -/
theorem prod_map_sort_subset {s t : Finset ι} (hst : s ⊆ t) (f : ι → M)
    (hf : ∀ i ∈ t, i ∉ s → f i = 1) :
    (s.sort.map f).prod = (t.sort.map f).prod := by
  classical
  have hfilter : (s.sort.filter fun i => f i != 1) =
      (t.sort.filter fun i => f i != 1) := by
    apply List.Pairwise.eq_of_mem_iff
      ((sortedLT_sort s).pairwise.filter _) ((sortedLT_sort t).pairwise.filter _)
    intro i
    simp only [List.mem_filter, mem_sort, bne_iff_ne]
    constructor
    · exact fun h => ⟨hst h.1, h.2⟩
    · exact fun h => ⟨by_contra fun hi => h.2 (hf i h.1 hi), h.2⟩
  calc
    _ = ((s.sort.filter fun i => f i != 1).map f).prod := by
      simpa only [List.filter_map, Function.comp_def, bne_iff_ne] using
        (List.prod_filter_bne_one (s.sort.map f)).symm
    _ = ((t.sort.filter fun i => f i != 1).map f).prod := by rw [hfilter]
    _ = _ := by
      simpa only [List.filter_map, Function.comp_def, bne_iff_ne] using
        List.prod_filter_bne_one (t.sort.map f)

/-- Sorted products agree when their index sets agree wherever the factor is not one. -/
theorem prod_map_sort_eq_of_ne_one (s t : Finset ι) (f : ι → M)
    (h : ∀ i, f i ≠ 1 → (i ∈ s ↔ i ∈ t)) :
    (s.sort.map f).prod = (t.sort.map f).prod := by
  classical
  have hs : (s.sort.map f).prod = ((s ∪ t).sort.map f).prod := by
    apply prod_map_sort_subset subset_union_left
    intro i hi his
    by_contra hfi
    exact his ((h i hfi).mpr ((mem_union.mp hi).resolve_left his))
  have ht : (t.sort.map f).prod = ((s ∪ t).sort.map f).prod := by
    apply prod_map_sort_subset subset_union_right
    intro i hi hit
    by_contra hfi
    exact hit ((h i hfi).mp ((mem_union.mp hi).resolve_right hit))
  exact hs.trans ht.symm

/-- Swapping two consecutive indices in a finite increasing product preserves it
when their factors commute. -/
theorem prod_map_sort_swap (s : Finset ι) (f : ι → M) {a b : ι}
    (hab : a < b) (ha : a ∈ s) (hb : b ∈ s)
    (hgap : ∀ i ∈ s, ¬ (a < i ∧ i < b)) (hcomm : Commute (f a) (f b)) :
    (s.sort.map (fun i => f (Equiv.swap a b i))).prod = (s.sort.map f).prod := by
  classical
  let l := (s.filter (· < a)).sort
  let r := (s.filter (b < ·)).sort
  have hl : ∀ i ∈ l, i < a := by simp [l]
  have hr : ∀ i ∈ r, b < i := by simp [r]
  -- Isolate the two consecutive indices between an unchanged prefix and suffix.
  have hsort : s.sort = l ++ [a, b] ++ r := by
    apply (sortedLT_sort s).eq_of_mem_iff
    · apply List.sortedLT_append.mpr
      refine ⟨?_, sortedLT_sort _, ?_⟩
      · apply List.sortedLT_append.mpr
        refine ⟨sortedLT_sort _, by simp [hab, List.sortedLT_nil], ?_⟩
        intro i hi j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact hl i hi
        · exact (hl i hi).trans hab
      · intro i hi j hj
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | rfl | rfl
        · exact (hl i hi).trans (hab.trans (hr j hj))
        · exact hab.trans (hr j hj)
        · exact hr j hj
    · intro i
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        l, r, mem_sort, mem_filter]
      constructor
      · intro hi
        have := hgap i hi
        by_cases hia : i = a <;> by_cases hib : i = b <;> grind
      · grind
  have hleft : l.map (fun i => f (Equiv.swap a b i)) = l.map f := by
    apply List.map_congr_left
    intro i hi
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt (hl i hi))
      (ne_of_lt ((hl i hi).trans hab))]
  have hright : r.map (fun i => f (Equiv.swap a b i)) = r.map f := by
    apply List.map_congr_left
    intro i hi
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt (hab.trans (hr i hi)))
      (ne_of_gt (hr i hi))]
  simp only [hsort, List.map_append, List.prod_append, hleft, hright,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [hcomm.eq]

end OrderedProduct

/-- A relation holds between the images of consecutive entries of `s` sorted in increasing order
exactly when it holds between the images of any two positions `x < y` of `s` with no position of
`s` strictly between them. -/
theorem isChain_map_sort_iff {γ : Type*} {r : γ → γ → Prop} {g : α → γ} :
    (s.sort.map g).IsChain r ↔
      ∀ x ∈ s, ∀ y ∈ s, x < y → (∀ z ∈ s, z ≤ x ∨ y ≤ z) → r (g x) (g y) := by
  have hl := sortedLT_sort s
  have hmem : ∀ {x}, x ∈ s.sort ↔ x ∈ s := mem_sort _
  rw [List.isChain_map, List.isChain_iff_getElem]
  refine ⟨fun h x hx y hy hxy hadj => ?_, fun h i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem.2 hx)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem.2 hy)
    have hik : i < k := hl.getElem_lt_getElem_iff.1 hxy
    obtain rfl : k = i + 1 := by
      by_contra hne
      have hi1 : i + 1 < s.sort.length := by omega
      rcases hadj _ (hmem.1 (List.getElem_mem hi1)) with h' | h'
      · exact absurd (hl.getElem_le_getElem_iff.1 h') (by omega)
      · exact absurd (hl.getElem_le_getElem_iff.1 h') (by omega)
    exact h i hk
  · refine h _ (hmem.1 (List.getElem_mem _)) _ (hmem.1 (List.getElem_mem _))
      (hl.getElem_lt_getElem_iff.2 (by omega)) fun z hz => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem.2 hz)
    rw [hl.getElem_le_getElem_iff, hl.getElem_le_getElem_iff]
    omega

/-- For an embedding `e` that is strictly antitone on `s`, mapping the increasing list of `s` along
`e` gives the decreasing list of the image of `s`, the reverse of its increasing list. -/
theorem _root_.StrictAntiOn.map_finsetSort {e : α ↪ β} (he : StrictAntiOn e s) :
    s.sort.map e = (s.map e).sort.reverse := by
  have hgt : (s.sort.map e).SortedGT := by
    rw [List.sortedGT_iff_pairwise, List.pairwise_map]
    exact (sortedLT_sort s).pairwise.imp_of_mem fun hx hy hxy =>
      he ((mem_sort _).1 hx) ((mem_sort _).1 hy) hxy
  rw [List.SortedLT.eq_of_mem_iff (sortedLT_sort (s.map e)) hgt.reverse fun x => by simp,
    List.reverse_reverse]

/-- The `m`-th element of `s` in increasing order has exactly `m` elements of `s` below it. -/
theorem card_filter_lt_orderEmbOfFin (s : Finset α) {k : ℕ} (h : #s = k) (m : Fin k) :
    #{j ∈ s | j < s.orderEmbOfFin h m} = m := by
  have e := map_orderEmbOfFin_univ s h
  generalize s.orderEmbOfFin h = a at e ⊢
  subst e
  rw [filter_map, card_map]
  simp only [Function.comp_def, RelEmbedding.coe_toEmbedding, OrderEmbedding.lt_iff_lt,
    filter_gt_eq_Iio, Fin.card_Iio]

/-- An element is the `m`-th smallest in `s` exactly when it belongs to `s` and
exactly `m` members of `s` lie strictly below it. -/
theorem orderEmbOfFin_eq_iff (s : Finset α) {k : ℕ} (h : #s = k) (m : Fin k) (a : α) :
    s.orderEmbOfFin h m = a ↔ a ∈ s ∧ #{b ∈ s | b < a} = m := by
  constructor
  · rintro rfl
    exact ⟨orderEmbOfFin_mem s h m, card_filter_lt_orderEmbOfFin s h m⟩
  · rintro ⟨ha, hcount⟩
    have hrange : a ∈ Set.range (s.orderEmbOfFin h) := (range_orderEmbOfFin s h).symm ▸ ha
    obtain ⟨n, rfl⟩ := Set.mem_range.mp hrange
    have hmn : m = n := Fin.ext (hcount.symm.trans (card_filter_lt_orderEmbOfFin s h n))
    exact congrArg (s.orderEmbOfFin h) hmn

/-- For a predicate `p` that passes to smaller elements, the `m`-th element of `s` in increasing
order satisfies `p` exactly when more than `m` elements of `s` satisfy `p`. -/
theorem lt_card_filter_iff_apply_orderEmbOfFin_of_imp (s : Finset α) {k : ℕ} (h : #s = k)
    (m : Fin k) (p : α → Prop) [DecidablePred p] (hp : ∀ a b, b ≤ a → p a → p b) :
    m < #{a ∈ s | p a} ↔ p (s.orderEmbOfFin h m) := by
  have e := map_orderEmbOfFin_univ s h
  generalize s.orderEmbOfFin h = a at e ⊢
  subst e
  rw [filter_map, card_map]
  exact Fin.lt_card_filter_univ_iff_apply_of_imp _ fun i j hji ↦ hp _ _ (a.monotone hji)

/-- The increasing enumeration of all elements of `Fin n` is the canonical cardinality cast. -/
theorem orderEmbOfFin_univ_apply {n : ℕ} (c : Fin #(univ : Finset (Fin n))) :
    (univ : Finset (Fin n)).orderEmbOfFin rfl c = finCongr (by simp) c := by
  have hcard : #(univ : Finset (Fin n)) = n := by simp
  calc
    _ = (univ : Finset (Fin n)).orderEmbOfFin hcard (finCongr hcard c) :=
      (orderEmbOfFin_eq_orderEmbOfFin_iff (s := univ) (h := rfl) (h' := hcard)
        (i := c) (j := finCongr hcard c)).2 rfl
    _ = finCongr hcard c :=
      congrFun (Finset.orderEmbOfFin_unique hcard (fun _ ↦ mem_univ _) strictMono_id).symm _

/-- The `m`-th element of a finset of `Fin n` in increasing order is at least `m`. -/
theorem val_le_val_orderEmbOfFin {n : ℕ} (s : Finset (Fin n)) {k : ℕ} (h : #s = k) (m : Fin k) :
    (m : ℕ) ≤ s.orderEmbOfFin h m :=
  calc (m : ℕ) = #{x ∈ s | x < s.orderEmbOfFin h m} := (s.card_filter_lt_orderEmbOfFin h m).symm
    _ ≤ #(Iio (s.orderEmbOfFin h m)) := card_le_card fun _ hx ↦ mem_Iio.2 (mem_filter.1 hx).2
    _ = s.orderEmbOfFin h m := Fin.card_Iio _

/-- **The increasing pairs of a finset.** The images of the pairs `i < j` in `Fin k` under the
increasing enumeration of a finset `s` of `k` elements of a linear order are the pairs `a < b`
with both endpoints in `s`. -/
theorem mem_map_prodMap_orderEmbOfFin_iff (s : Finset α) {k : ℕ} (h : #s = k) {p : α × α} :
    p ∈ ({q | q.1 < q.2} : Finset (Fin k × Fin k)).map
        ((s.orderEmbOfFin h).toEmbedding.prodMap (s.orderEmbOfFin h).toEmbedding) ↔
      p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s := by
  constructor
  · rintro hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    simpa using hq
  · rintro ⟨hlt, h₁, h₂⟩
    obtain ⟨i, hi⟩ : p.1 ∈ Set.range (s.orderEmbOfFin h) := by simpa using h₁
    obtain ⟨j, hj⟩ : p.2 ∈ Set.range (s.orderEmbOfFin h) := by simpa using h₂
    refine mem_map.2 ⟨(i, j), ?_, ?_⟩
    · simpa [← hi, ← hj] using hlt
    · simp [hi, hj]

/-- The increasing enumeration of `{a, b}` for `a < b`, composed with the order isomorphism
`Fin 2 ≃o Fin k`, is `![a, b]`. -/
theorem orderEmbOfFin_pair_comp_castOrderIso {a b : α} (hab : a < b) {k : ℕ}
    (h : ({a, b} : Finset α).card = k) :
    ⇑(({a, b} : Finset α).orderEmbOfFin h) ∘
      ⇑(Fin.castOrderIso ((card_pair hab.ne).symm.trans h)) = ![a, b] := by
  let e : Fin 2 ≃o Fin k := Fin.castOrderIso ((card_pair hab.ne).symm.trans h)
  have hf : StrictMono ![a, b] :=
    Fin.strictMono_iff_lt_succ.mpr (Fin.forall_fin_one.mpr hab)
  refine ((orderEmbOfFin _ h).strictMono.comp e.strictMono).eq_of_range_eq hf ?_
  simp [Set.range_comp, e.surjective.range_eq, Set.pair_comm]

/-- For `i < i'` in `Fin (n + 2)`, the increasing enumeration of `{i, i'}ᶜ` is
`i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove`. -/
theorem orderEmbOfFin_compl_pair {n : ℕ} {i i' : Fin (n + 2)} (hi : i < i')
    (hIc : ({i, i'} : Finset (Fin (n + 2)))ᶜ.card = n) :
    ⇑(({i, i'} : Finset (Fin (n + 2)))ᶜ.orderEmbOfFin hIc) =
      i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove := by
  set f : Fin n → Fin (n + 2) :=
    i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove
  have hf : StrictMono f := (Fin.strictMono_succAbove i').comp (Fin.strictMono_succAbove _)
  refine (orderEmbOfFin _ hIc).strictMono.eq_of_range_eq hf ?_
  have hsucc : i'.succAbove (i.castPred (Fin.ne_last_of_lt hi)) = i :=
    Fin.succAbove_of_castSucc_lt _ _ (by simpa using hi)
  have himg : i'.succAbove '' {i.castPred (Fin.ne_last_of_lt hi)}ᶜ =
      Set.range i'.succAbove \ {i} := by
    rw [Set.image_compl_eq_range_sdiff_image Fin.succAbove_right_injective,
      Set.image_singleton, hsucc]
  rw [range_orderEmbOfFin, coe_compl, coe_pair, Set.range_comp, Fin.range_succAbove, himg,
    Fin.range_succAbove]
  ext x
  simp [not_or, and_comm]

section Collapse

variable {n : ℕ}

/-- The number of elements of `Fin n` outside `S` below `j`. When the elements of `S` are deleted
and the remaining ones are renumbered in increasing order, the position `j`, between the elements
`j - 1` and `j`, becomes the position `S.collapse j`. -/
def collapse (S : Finset (Fin n)) (j : ℕ) : ℕ :=
  #(Sᶜ.filter fun k : Fin n => (k : ℕ) < j)

theorem collapse_def (S : Finset (Fin n)) (j : ℕ) :
    S.collapse j = #(Sᶜ.filter fun k : Fin n => (k : ℕ) < j) :=
  (rfl)

@[simp]
theorem collapse_zero (S : Finset (Fin n)) : S.collapse 0 = 0 := by
  simp [collapse]

/-- A renumbered position is at most the number of remaining elements. -/
theorem collapse_le_card (S : Finset (Fin n)) (j : ℕ) : S.collapse j ≤ #Sᶜ :=
  card_le_card (filter_subset _ _)

/-- The position `i` comes strictly before the position `j` after the deletion exactly when a
remaining element lies between them. -/
theorem collapse_lt_collapse_iff {S : Finset (Fin n)} {i j : ℕ} :
    S.collapse i < S.collapse j ↔ ∃ k ∉ S, i ≤ (k : ℕ) ∧ (k : ℕ) < j := by
  refine ⟨fun h => ?_, fun ⟨k, hk, hik, hkj⟩ => card_lt_card ?_⟩
  · by_contra hne
    refine h.not_ge (card_le_card fun k hk => ?_)
    simp only [mem_filter, mem_compl] at hk ⊢
    exact ⟨hk.1, by_contra fun hik => hne ⟨k, hk.1, not_lt.1 hik, hk.2⟩⟩
  · refine (ssubset_iff_of_subset fun l hl => ?_).2 ⟨k, ?_, ?_⟩
    · simp only [mem_filter] at hl ⊢
      exact ⟨hl.1, by omega⟩
    · simpa [mem_filter] using ⟨hk, hkj⟩
    · simp only [mem_filter, not_and, not_lt]
      exact fun _ => hik

/-- The positions are renumbered monotonically. -/
theorem collapse_mono (S : Finset (Fin n)) : Monotone S.collapse :=
  fun _ _ hij => card_le_card fun k hk => by
    simp only [mem_filter] at hk ⊢
    exact ⟨hk.1, by omega⟩

/-- Passing a remaining element increases a renumbered position by one. -/
theorem collapse_succ_of_notMem {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) :
    S.collapse (k + 1) = S.collapse k + 1 := by
  rw [collapse, collapse, ← card_insert_of_notMem (s := Sᶜ.filter _) (a := k) (by simp)]
  congr 1
  ext l
  simp only [mem_filter, mem_compl, mem_insert]
  grind [Fin.ext_iff]

/-- Passing a deleted element does not change a renumbered position: the positions in front of
and after a deleted element are identified. -/
theorem collapse_succ_of_mem {S : Finset (Fin n)} {k : Fin n} (hk : k ∈ S) :
    S.collapse (k + 1) = S.collapse k := by
  rw [collapse, collapse]
  congr 1
  ext l
  simp only [mem_filter, mem_compl]
  grind [Fin.ext_iff]

/-- The remaining element numbered `k` is in front of the renumbered position `k`. -/
@[simp]
theorem collapse_orderEmbOfFin (S : Finset (Fin n)) (k : Fin #Sᶜ) :
    S.collapse (Sᶜ.orderEmbOfFin rfl k) = k :=
  Sᶜ.card_filter_lt_orderEmbOfFin rfl k

/-- The renumbered position in front of a remaining element `k` is followed by a remaining
element (`k` itself), so it is the number of a remaining element. -/
theorem collapse_lt_card {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) : S.collapse k < #Sᶜ := by
  have := S.collapse_le_card (k + 1)
  rw [collapse_succ_of_notMem hk] at this
  omega

/-- Distinct remaining elements get distinct numbers. -/
theorem collapse_injOn (S : Finset (Fin n)) :
    Set.InjOn (fun k : Fin n => S.collapse k) (Sᶜ : Finset (Fin n)) := by
  intro k hk l hl h
  rw [coe_compl, Set.mem_compl_iff, mem_coe] at hk hl
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · exact absurd h (collapse_lt_collapse_iff.2 ⟨k, hk, le_rfl, hkl⟩).ne
  · exact hkl
  · exact absurd h (collapse_lt_collapse_iff.2 ⟨l, hl, le_rfl, hkl⟩).ne'

/-- A remaining element `k` gets the number `S.collapse k`. -/
@[simp]
theorem orderEmbOfFin_collapse {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) :
    Sᶜ.orderEmbOfFin rfl ⟨S.collapse k, collapse_lt_card hk⟩ = k :=
  S.collapse_injOn (mem_coe.2 (orderEmbOfFin_mem Sᶜ rfl _)) (mem_coe.2 (mem_compl.2 hk))
    (S.collapse_orderEmbOfFin _)

end Collapse

/-- Sorting the points of a finset `B` of `Fin n` moved along the reversal `Fin.revPerm` lists the
images under `Fin.rev` of the sorted points of `B` in reversed order. -/
theorem sort_map_revPerm {n : ℕ} (B : Finset (Fin n)) :
    (B.map Fin.revPerm.toEmbedding).sort = (B.sort.map Fin.rev).reverse := by
  have h := StrictAntiOn.map_finsetSort (e := Fin.revPerm.toEmbedding) (s := B)
    fun i _ j _ hij => by simpa using hij
  rw [Equiv.coe_toEmbedding, show ⇑Fin.revPerm = @Fin.rev n from funext Fin.revPerm_apply] at h
  rw [h, List.reverse_reverse]

/-- Sorting a finset `B` of `Fin n` and then moving its points along `finRotate n` gives a cyclic
rotation of the sorted list of the moved points: the order is unchanged except that the last
position, which moves to `0`, goes from the end of the list to its front. -/
theorem isRotated_sort_map_finRotate {n : ℕ} (B : Finset (Fin n)) :
    B.sort.map (finRotate n) ~r (B.map (finRotate n).toEmbedding).sort := by
  cases n with
  | zero => simp [eq_empty_of_isEmpty B]
  | succ n =>
    -- Away from the last position, `finRotate` is strictly monotone, so it commutes with sorting.
    have hsort {C : Finset (Fin (n + 1))} (hC : Fin.last n ∉ C) :
        (C.map (finRotate (n + 1)).toEmbedding).sort = C.sort.map (finRotate (n + 1)) := by
      have hmono : StrictMonoOn (finRotate (n + 1)).toEmbedding C := fun i hi j hj hij => by
        rw [Fin.lt_def] at hij ⊢
        simp only [Equiv.coe_toEmbedding, coe_finRotate_of_ne_last (ne_of_mem_of_not_mem hi hC),
          coe_finRotate_of_ne_last (ne_of_mem_of_not_mem hj hC)]
        omega
      rw [← hmono.map_finsetSort, Equiv.coe_toEmbedding]
    by_cases hB : Fin.last n ∈ B
    · set C := B.erase (Fin.last n)
      have hC : Fin.last n ∉ C := notMem_erase _ _
      have hBC : B.sort = C.sort ++ [Fin.last n] := by
        refine List.SortedLT.eq_of_mem_iff (sortedLT_sort B)
          (List.sortedLT_append.2 ⟨sortedLT_sort C,
            List.sortedLT_cons.2 ⟨by simp, List.sortedLT_nil⟩, fun x hx y hy => ?_⟩) fun x => ?_
        · rw [List.mem_singleton.1 hy, Fin.lt_last_iff_ne_last]
          exact ne_of_mem_of_not_mem ((mem_sort _).1 hx) hC
        · simp only [mem_sort, List.mem_append, List.mem_singleton, C, mem_erase]
          by_cases hx : x = Fin.last n <;> simp [hx, hB]
      have h0 : (finRotate (n + 1)).symm 0 = Fin.last n :=
        (finRotate (n + 1)).symm_apply_eq.2 finRotate_last.symm
      -- The last position moves to `0`, which comes first among the moved points.
      have hBC' : (B.map (finRotate (n + 1)).toEmbedding).sort =
          0 :: C.sort.map (finRotate (n + 1)) := by
        rw [← insert_erase hB, map_insert, Equiv.coe_toEmbedding, finRotate_last,
          sort_insert _ (fun _ _ => Fin.zero_le _) (by rw [mem_map_equiv, h0]; exact hC), hsort hC]
      rw [hBC, hBC']
      simpa using List.isRotated_append (l := C.sort.map (finRotate (n + 1))) (l' := [0])
    · rw [hsort hB]

/-- Removing the position of `i` from the increasing enumeration of `s` gives the increasing
enumeration of `s.erase i`. -/
theorem removeNth_orderEmbOfFin_symm_eq {I : Type*} [LinearOrder I]
    (i : I) (s : Finset I) (hi : i ∈ s) {n : ℕ} (hsCard : s.card = n + 1)
    (hn : (s.erase i).card = n) :
    ((s.orderIsoOfFin hsCard).symm ⟨i, hi⟩).removeNth (fun j ↦ s.orderEmbOfFin hsCard j) =
      (s.erase i).orderEmbOfFin hn := by
  let e : Fin (n + 1) ↪o I := s.orderEmbOfFin hsCard
  let k : Fin (n + 1) := (s.orderIsoOfFin hsCard).symm ⟨i, hi⟩
  have hek : e k = i :=
    congrArg Subtype.val ((s.orderIsoOfFin hsCard).apply_symm_apply ⟨i, hi⟩)
  apply orderEmbOfFin_unique
  · intro j
    exact mem_erase.mpr ⟨fun h ↦ k.succAbove_ne j (e.injective (h.trans hek.symm)),
      orderEmbOfFin_mem s hsCard _⟩
  · exact e.strictMono.comp (Fin.strictMono_succAbove k)

/-- The product over all but one index of the increasing enumeration of a finset is the product
over the finset with the corresponding element erased. -/
@[to_additive /-- The sum over all but one index of the increasing enumeration of a finset is the
sum over the finset with the corresponding element erased. -/]
theorem prod_erase_orderEmbOfFin (s : Finset α) {n : ℕ} (h : s.card = n) (p : Fin n)
    {M : Type*} [CommMonoid M] (f : α → M) :
    ∏ q ∈ Finset.univ.erase p, f (s.orderEmbOfFin h q) =
      ∏ x ∈ s.erase (s.orderEmbOfFin h p), f x := by
  have he := Finset.prod_map (Finset.univ.erase p) (s.orderEmbOfFin h).toEmbedding f
  rw [Finset.map_erase, Finset.map_orderEmbOfFin_univ, RelEmbedding.coe_toEmbedding] at he
  exact he.symm

/-- Sorting a finset splits it at any element. -/
theorem sort_eq_sort_filter_lt_append (T : Finset α) (a : α) :
    T.sort = (T.filter (· < a)).sort ++ (T.filter (a ≤ ·)).sort := by
  refine (Finset.sortedLT_sort T).eq_of_mem_iff ?_ fun x ↦ ?_
  · refine List.sortedLT_append.mpr ⟨Finset.sortedLT_sort _, Finset.sortedLT_sort _,
      fun x hx y hy ↦ ?_⟩
    simp only [Finset.mem_sort, Finset.mem_filter] at hx hy
    exact hx.2.trans_le hy.2
  · simp only [Finset.mem_sort, List.mem_append, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_or_ge x a with h | h
      exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx

/-- The sorted elements at least `a ∈ T` are `a` followed by those larger than `a`. -/
theorem sort_filter_le_eq_cons (T : Finset α) {a : α} (ha : a ∈ T) :
    (T.filter (a ≤ ·)).sort = a :: (T.filter (a < ·)).sort := by
  have : T.filter (a ≤ ·) = insert a (T.filter (a < ·)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hc, hac⟩
      rcases hac.lt_or_eq with h | rfl
      exacts [Or.inr ⟨hc, h⟩, Or.inl rfl]
    · rintro (rfl | ⟨hc, hac⟩)
      exacts [⟨ha, le_rfl⟩, ⟨hc, hac.le⟩]
  rw [this, Finset.sort_insert]
  · exact fun c hc ↦ (Finset.mem_filter.mp hc).2.le
  · exact fun h ↦ lt_irrefl a (Finset.mem_filter.mp h).2

/-- The elements larger than `a` are those at least its successor `b`. -/
theorem filter_lt_eq_filter_le (T : Finset α) {a b : α} (hab : a < b)
    (hnext : ∀ c ∈ T, a < c → b ≤ c) : T.filter (a < ·) = T.filter (b ≤ ·) := by
  ext c
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, hnext c hc h⟩, fun ⟨hc, h⟩ ↦ ⟨hc, hab.trans_le h⟩⟩

section OrderEmbOfFinSubset

variable {t u : Finset α} {m k n : ℕ}

/-- The positions of the elements of `s` in the increasing enumeration of a superset `u`:
the `i`-th element of `s` is the `orderEmbOfFinSubset h hs hu i`-th element of `u`. -/
def orderEmbOfFinSubset (h : s ⊆ u) (hs : s.card = m) (hu : u.card = n) :
    Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ (u.orderIsoOfFin hu).symm ⟨s.orderEmbOfFin hs i, h (s.orderEmbOfFin_mem hs i)⟩)
    ((u.orderIsoOfFin hu).symm.strictMono.comp fun _ _ hij ↦
      Subtype.mk_lt_mk.mpr ((s.orderEmbOfFin hs).strictMono hij))

/-- The entry of `u` at the new position is the original entry of `s`. -/
@[simp] theorem orderEmbOfFin_orderEmbOfFinSubset (h : s ⊆ u) (hs : s.card = m)
    (hu : u.card = n) (i : Fin m) :
    u.orderEmbOfFin hu (orderEmbOfFinSubset h hs hu i) = s.orderEmbOfFin hs i := by
  rw [orderEmbOfFinSubset, OrderEmbedding.coe_ofStrictMono, ← coe_orderIsoOfFin_apply,
    OrderIso.apply_symm_apply]

/-- Enumerating `u` at the positions selected by `s` enumerates `s`. -/
@[simp] theorem orderEmbOfFin_comp_orderEmbOfFinSubset (h : s ⊆ u) (hs : s.card = m)
    (hu : u.card = n) :
    ⇑(u.orderEmbOfFin hu) ∘ ⇑(orderEmbOfFinSubset h hs hu) = ⇑(s.orderEmbOfFin hs) :=
  funext (orderEmbOfFin_orderEmbOfFinSubset h hs hu)

/-- The `i`-th element of `s` is at position `j` of `u` exactly when it is the `j`-th element of
`u`. -/
theorem orderEmbOfFinSubset_eq_iff (h : s ⊆ u) (hs : s.card = m) (hu : u.card = n) (i : Fin m)
    (j : Fin n) :
    orderEmbOfFinSubset h hs hu i = j ↔ s.orderEmbOfFin hs i = u.orderEmbOfFin hu j := by
  rw [← (u.orderEmbOfFin hu).eq_iff_eq, orderEmbOfFin_orderEmbOfFinSubset]

/-- Including `s` in itself does not change any positions. -/
@[simp] theorem orderEmbOfFinSubset_self (hs : s.card = m) (i : Fin m) :
    orderEmbOfFinSubset Subset.rfl hs hs i = i :=
  (orderEmbOfFinSubset_eq_iff _ hs hs i i).mpr rfl

/-- Successive inclusions select the same positions as the composite inclusion. -/
@[simp] theorem orderEmbOfFinSubset_orderEmbOfFinSubset (h : s ⊆ t) (h' : t ⊆ u)
    (hs : s.card = m) (ht : t.card = k) (hu : u.card = n) (i : Fin m) :
    orderEmbOfFinSubset h' ht hu (orderEmbOfFinSubset h hs ht i) =
      orderEmbOfFinSubset (h.trans h') hs hu i := by
  rw [orderEmbOfFinSubset_eq_iff, orderEmbOfFin_orderEmbOfFinSubset,
    orderEmbOfFin_orderEmbOfFinSubset]

/-- A position of `u` is selected by the inclusion of `s` exactly when its entry lies in `s`. -/
@[simp] theorem exists_orderEmbOfFinSubset_eq_iff (h : s ⊆ u) (hs : s.card = m)
    (hu : u.card = n) (i : Fin n) :
    (∃ j, orderEmbOfFinSubset h hs hu j = i) ↔ u.orderEmbOfFin hu i ∈ s := by
  rw [← mem_coe, ← range_orderEmbOfFin s hs, Set.mem_range]
  simp only [← orderEmbOfFin_orderEmbOfFinSubset h hs hu, (u.orderEmbOfFin hu).eq_iff_eq]

/-- The positions of two disjoint subsets covering `u` form a shuffle of the positions of `u`. -/
theorem isShuffle_orderEmbOfFinSubset (h : s ⊆ u) (h' : t ⊆ u) (hd : Disjoint s t)
    (hc : u ⊆ s ∪ t) (hs : s.card = m) (ht : t.card = k) (hu : u.card = n) :
    TauCeti.IsShuffle (orderEmbOfFinSubset h hs hu) (orderEmbOfFinSubset h' ht hu) where
  left_strictMono := (orderEmbOfFinSubset h hs hu).strictMono
  right_strictMono := (orderEmbOfFinSubset h' ht hu).strictMono
  isCompl := by
    refine ⟨Set.disjoint_left.mpr fun i hi hj ↦ ?_, codisjoint_iff.mpr <| Set.eq_univ_of_forall
      fun i ↦ ?_⟩
    · exact disjoint_left.mp hd ((exists_orderEmbOfFinSubset_eq_iff h hs hu i).mp hi)
        ((exists_orderEmbOfFinSubset_eq_iff h' ht hu i).mp hj)
    · simp only [Set.mem_union, Set.mem_range, exists_orderEmbOfFinSubset_eq_iff]
      exact mem_union.mp (hc (u.orderEmbOfFin_mem hu i))

end OrderEmbOfFinSubset

end LinearOrder

open Classical in
/-- If every element of `I` is at most `s` and `s ≤ t`, then the sequence `⊥`, the elements of
`I` in increasing order, `s`, then constantly `t` (from index `I.card + 2` on), is monotone in
`ℕ`. -/
theorem monotone_bot_orderEmbOfFin_snoc {T : Type*} [LinearOrder T] [OrderBot T] (I : Finset T)
    {s t : T}
    (hI : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) :
    Monotone (fun n : ℕ ↦ if h : n = 0 then (⊥ : T) else
      if h : n ≤ I.card then I.orderEmbOfFin rfl ⟨n - 1, by omega⟩ else
        if n = I.card + 1 then s else t) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n = 0
  · simp [hn]
  by_cases hnI : n ≤ I.card
  · by_cases hnI' : n + 1 ≤ I.card
    · simp [hn, hnI, hnI']
    · have hncard : n = I.card := by omega
      have hcard : I.card ≠ 0 := by omega
      have h1 : ¬I.card + 1 ≤ I.card := by omega
      subst hncard
      simpa [hcard, h1] using hI _ (I.orderEmbOfFin_mem rfl ⟨I.card - 1, by omega⟩)
  · by_cases hncard : n = I.card + 1
    · have h1 : ¬I.card + 1 ≤ I.card := by omega
      have h2 : ¬I.card + 1 + 1 ≤ I.card := by omega
      subst hncard
      simp [hst, h1, h2]
    · have hne : n ≠ I.card := by omega
      have h1 : ¬n + 1 ≤ I.card := by omega
      simp [hn, hnI, hncard, hne, h1]

section SortedDifferences

variable {β : Type*} [LinearOrder β] [Sub β]

/-- The differences of consecutive entries of the sorted list of a finite set `s`, closed up by
`c`, form the multiset image of `s` under any function `F` such that `F y` is the distance from
`y` to the next element of `s` above it, and `c - y` when `y` is the largest element of `s`. -/
theorem coe_zipWith_sub_sort_tail_append_singleton_eq_map (s : Finset β) (c : β) {F : β → β}
    (hF : ∀ y ∈ s, (∀ z, IsLeast ((s : Set β) ∩ Set.Ioi y) z → F y = z - y) ∧
      (IsGreatest (s : Set β) y → F y = c - y)) :
    ((List.zipWith (· - ·) ((s.sort (· ≤ ·)).tail ++ [c]) (s.sort (· ≤ ·)) : List β) :
      Multiset β) = s.val.map F := by
  set l := s.sort (· ≤ ·) with hl
  have hset : (s : Set β) = {x | x ∈ l} := by ext; simp [hl]
  have key : List.zipWith (· - ·) (l.tail ++ [c]) l = l.map F := by
    refine List.ext_getElem (by simp; omega) fun i _ h₂ => ?_
    have hi : i < l.length := by simpa using h₂
    have hmem : l[i] ∈ s := (mem_sort _).1 (List.getElem_mem hi)
    rw [List.getElem_zipWith_sub_tail_append_singleton, List.getElem_map]
    by_cases h' : i + 1 < l.length
    · have h1 := (sortedLT_sort s).isLeast_inter_Ioi_getElem_succ h'
      rw [← hset] at h1
      rw [dite_eq_left h', (hF _ hmem).1 _ h1]
    · have h1 := (sortedLT_sort s).sortedLE.isGreatest_getElem_of_not_succ_lt hi h'
      rw [← hset] at h1
      rw [dite_eq_right h', (hF _ hmem).2 h1]
  rw [key, ← Multiset.map_coe, hl, sort_eq]

end SortedDifferences

section Endpoints

variable {α : Type*} [LinearOrder α] {s : Finset α} {a : α}

/-- The sorted list of a finset starts with its least element. -/
theorem head?_sort (h : IsLeast (s : Set α) a) : (s.sort (· ≤ ·)).head? = some a := by
  have hs : 0 < (s.sort (· ≤ ·)).length := List.length_pos_of_mem ((mem_sort _).2 (mem_coe.1 h.1))
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hs, sorted_zero_eq_min',
    (isLeast_min' s ⟨a, h.1⟩).unique h]

/-- The sorted list of a finset ends with its greatest element. -/
theorem getLast?_sort (h : IsGreatest (s : Set α) a) :
    (s.sort (· ≤ ·)).getLast? = some a := by
  have hs : 0 < (s.sort (· ≤ ·)).length := List.length_pos_of_mem ((mem_sort _).2 (mem_coe.1 h.1))
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hs one_pos),
    sorted_last_eq_max', (isGreatest_max' s ⟨a, h.1⟩).unique h]

end Endpoints

section Lex

variable {α : Type*} [LinearOrder (Lex α)]

/-- The increasing enumeration of a finset `s` in the lexicographic order of `Lex α`
(`Finset.strictMono_lexEquivOfFin`). -/
noncomputable def lexEquivOfFin (s : Finset α) : Fin s.card ≃ s :=
  ((s.map toLex.toEmbedding).orderIsoOfFin (card_map _)).toEquiv.trans
    (Equiv.subtypeEquiv ofLex fun x ↦ by simp)

/-- The lexicographic enumeration of a finset is increasing for the lexicographic order. -/
theorem strictMono_lexEquivOfFin (s : Finset α) :
    StrictMono fun i ↦ toLex (s.lexEquivOfFin i : α) :=
  -- The enumeration is `orderIsoOfFin` followed by `ofLex`, and `toLex ∘ ofLex` is the identity
  -- by definition, so the order isomorphism's monotonicity is the claim.
  ((s.map toLex.toEmbedding).orderIsoOfFin (card_map _)).strictMono

/-- Any enumeration of a finset `s` by `Fin s.card` that is increasing for the lexicographic order
is `Finset.lexEquivOfFin s`. -/
theorem lexEquivOfFin_unique {s : Finset α} {f : Fin s.card → α} (hfs : ∀ i, f i ∈ s)
    (hf : StrictMono fun i ↦ toLex (f i)) : f = fun i ↦ (s.lexEquivOfFin i : α) := by
  have hs : (s.map toLex.toEmbedding).card = s.card := card_map _
  have h₁ := orderEmbOfFin_unique hs (fun i ↦ mem_map_of_mem _ (hfs i)) hf
  have h₂ := orderEmbOfFin_unique hs (fun i ↦ mem_map_of_mem _ (s.lexEquivOfFin i).property)
    s.strictMono_lexEquivOfFin
  exact funext fun i ↦ toLex.injective (congrFun (h₁.trans h₂.symm) i)

end Lex

end Finset

namespace Nat

/-- Sorting the interval `[a, b)` of natural numbers gives the list `a, a + 1, …, b - 1`. -/
@[simp]
theorem sort_Ico (a b : ℕ) : (Finset.Ico a b).sort = List.range' a (b - a) := by
  rw [Nat.Ico_eq_range']
  exact List.mergeSort_eq_self _ List.pairwise_le_range'

end Nat
