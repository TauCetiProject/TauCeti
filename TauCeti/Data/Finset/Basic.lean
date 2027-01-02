/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Set.PowersetCard

/-!
# Finite-set infrastructure

* `Finset.instNonemptySubtypeNonempty` gives a nonempty finite subset of a nonempty type.
* `Finset.exists_nat_prod_lt` bounds both coordinates of a finite set of pairs of
  natural numbers.
* `Finset.exists_perm_eqOn_le_apply` gives a permutation of `ℕ` fixing one finite set pointwise
  and carrying a disjoint one past any bound, and `Finset.exists_perm_prod_fix_and_le` gives a
  permutation of `ℕ` fixing every index of `tA ⊆ S ×ˢ S` and moving both coordinates of every
  index of `tB ⊆ S' ×ˢ S'` past a bound, for disjoint `S` and `S'`.
* `TauCeti.product_union_eq_union_product` rearranges a union of products of finsets.
* `TauCeti.card_nonempty_finset` gives the `Nat.card` of the nonempty finsets of a type, counting
  them when the type is finite.
* `TauCeti.card_even_card_finset` and `TauCeti.card_odd_card_finset` count the finsets of a
  nonempty finite type by the parity of their cardinality: each parity accounts for exactly half
  of them.
* `Finset.filter_lt_eq_insert_of_forall_lt` splits the elements of a finite set after `s` into its
  first such element and the elements after a later point.
* `Finset.convex_filter_erase_le` shows that the elements of a finite set up to a given point, once
  a lower bound `m` of the set is removed, contain every element of the set between two of them.
* `Finset.sum_powerset_neg_one_pow_card_of_ring` evaluates the alternating sum over the subsets of
  a finset in an arbitrary ring.
* `Finset.sum_powerset_neg_one_pow_mul_eq_zero` pairs subsets that differ by one element
  to cancel a signed sum.
* `Finset.sum_Icc_neg_one_pow_card_sub_card_left` and
  `Finset.sum_Icc_neg_one_pow_card_sub_card_right` compute the Möbius function of the Boolean
  lattice of finsets: the signed sum over an interval `[s, t]` is `1` if `s = t` and `0`
  otherwise.
* `Finset.sum_powerset_sum_powerset_eq_sum_powerset_sum_Icc` interchanges a double sum over
  `S ∈ U.powerset` and `T ∈ S.powerset` into a sum over `T ∈ U.powerset` and `S ∈ Icc T U`.
* `Finset.neg_one_pow_card_filter_lt_mul_insert`, `Finset.neg_one_pow_card_filter_lt_mul_erase`
  and `Finset.neg_one_pow_card_filter_lt_mul_insert_insert` show that inserting a new element and
  deleting an existing element of an ordered finset in either order, deleting two distinct
  elements in either order, or inserting two distinct new elements in either order, gives
  opposite Koszul signs.
* `Finset.card_filter_lt_add_card_filter_gt_add_one` and
  `Finset.card_filter_lt_add_card_filter_gt_of_notMem` split a finset of a linear order at one of
  its elements or at a point outside it, and `Finset.filter_lt_subset_Ioo` and
  `Finset.filter_gt_subset_Ioo` place the two halves of a finset inside an open interval between
  the split point and an endpoint;
  `Finset.filter_lt_subset_Ioo_of_subset_Ioi` and `Finset.filter_gt_subset_Ioi` are the versions
  without an upper endpoint.
  `Finset.add_one_add_card_erase_eq_zero` and `Finset.neg_card_filter_lt_add_neg_card_filter_gt`
  are the corresponding identities for an integer cancelling the cardinality of the finset, and
  `Finset.add_card_image_eq_zero_iff` compares this condition for a finset and its image under an
  injective map.
* `Finset.card_filter_apply_lt_add_card_filter_apply_gt_add_one` splits a finset at one of its
  elements by the values of a key that is injective on it.
* `Finset.card_filter_apply_lt_lt_card_filter_apply_lt`, `Finset.card_filter_apply_lt_lt_card`,
  `Finset.injOn_card_filter_apply_lt` and `Finset.exists_card_filter_apply_lt_eq` describe the
  positions `#{c ∈ s | f a < f c}` of the elements of a finset `s` in the decreasing order of a key
  `f : ι → α` with values in an order: they decrease as the key grows, lie below `#s`, and, for a
  key injective on `s`, enumerate the numbers below `#s` without repetition.
* `Finset.Nonempty.exists_forall_lt_insert_eq` writes a nonempty finset of a linear order as its
  minimum inserted into a finset above it, and `Finset.min'_insert_of_forall_le` recovers that
  minimum. `Finset.filter_exists_lt_insert_of_forall_lt` recovers the finset above it, as the
  elements that exceed some element.
* `Finset.filter_lt_eq_erase_of_forall_le` identifies the elements above a lower bound with the
  erasure of the lower bound.
* `Finset.exists_adjacent_eq_of_not_card_image_and_image_subset_Ioo` finds two consecutive points
  identified by a monotone map that is not injective on a finset `T` inside `Ioo a b`, or does not
  map it strictly between the images of `a` and `b`, and
  `Finset.card_image_comp_eq_and_image_comp_subset_Ioo_iff` splits that condition for a composite
  of maps. `StrictMono.image_subset_Ioo` maps a finset inside `Ioo a b` into the interval between
  the images of `a` and `b` under a strictly monotone map, and
  `StrictMono.exists_image_eq_of_subset_Ioo` lifts such an interval and finset along it.
* `Finset.card_symmDiff_add_two_mul_card_inter` and `Finset.even_card_symmDiff_iff` compare the
  cardinality of a symmetric difference with the cardinalities of its two arguments: exactly, and
  modulo two.
* `Finset.symmDiff_singleton`: the symmetric difference with `{a}` removes or inserts `a`. By
  `Finset.apply_symmDiff_singleton_eq_add_or_sub`, a function that changes by `± c` when `a` is
  inserted also does so when `a` is flipped in this way.
  `Finset.card_symmDiff_singleton_eq_add_one_or_eq_add_one`,
  `Finset.card_lt_card_symmDiff_singleton_iff` and `Finset.card_symmDiff_singleton_lt_card_iff`
  say that the flip changes the cardinality by one, upwards exactly when `a ∉ s`.
* `Finset.eq_or_eq_of_mem_pair`: every element of the pair `{a, b}`, as a subtype, is `a` or
  `b`.
* `Finset.map_swap_pair`, `Finset.map_swap_pair_right`, `Finset.map_swap_eq_self_iff` and
  `Finset.comp_finsetCongr_swap_eq_self_iff` describe how a transposition moves a finset around
  and acts on functions of finsets, and
  `Finset.mem_map_swap_symmDiff_pair_iff`, `Finset.involutive_map_swap_symmDiff_pair` and
  `Finset.map_swap_symmDiff_pair_eq_self_iff` do the same for a transposition composed with the
  toggle of the two transposed points.
* `Finset.mem_map_swap_prodCongr_refl_iff_of_ne` and
  `Finset.mk_mem_map_swap_prodCongr_refl_iff` describe membership in a finset of pairs whose
  first coordinates are transposed.
* `Finset.union_eq_union_and_disjoint_and_disjoint_of_repartition` shows that two pairs of
  disjoint finsets partition the same elements, given two such partitions with which they agree
  away from a set of exceptional elements, and a comparison at the exceptional elements.
* `Finset.sum_filter_le_sum_filter_le` reindexes a double sum over chains in a finite type with a
  `≤` relation.
* `Finset.sum_sum_add_swap_mul` splits `∑ i ∈ s, (∑ j ∈ s, (a i j + a j i)) * f i` into the
  double sums of `a i j * f i` and `a i j * f j`.
* `Finset.filter_ne_product_of_disjoint` says that every pair in the product of disjoint finsets
  has distinct coordinates, `Finset.filter_ne_product_nonempty` finds such a pair when the first
  factor has two elements and the second is nonempty, `Finset.card_filter_ne_product` counts the
  pairs with distinct coordinates in any product by their first coordinate,
  `Finset.card_filter_ne_product_comm`
  says that this count is symmetric in the two factors,
  `Finset.card_mul_card_le_two_mul_card_filter_ne_product` says that these pairs make up at least
  half of the product when the second factor has at least two elements, and
  `Finset.card_filter_ne_product_mul_card_le` bounds the proportion of these pairs in a
  subproduct of the product of two equal or disjoint finsets. Likewise
  `Finset.sq_mul_card_filter_ne_product_le` says that a rectangle with `ε`-fraction sides carries
  an `ε²`-fraction of the distinct pairs of a disjoint block, and `Finset.card_offDiag_le_sq`
  states `#s.offDiag ≤ #s ^ 2`.
* `Finset.mapsTo_sub_offDiag_erase_zero`: differences of off-diagonal pairs are nonzero.
* `TauCeti.sum_piecewise_eq_sum_update_of_card_eq_succ` reindexes a sum of `Finset.piecewise` terms
  over the subsets of size one less than `card ι` as a sum of `Function.update` terms over `ι`. It
  is what turns a formula indexed by "all but one point" into one indexed by the omitted point, as
  in the change-origin and derivative computations for multilinear series.
* `Finset.injOn_insert_erase` keeps a map injective on a finset when one point is replaced by
  another point with the same image, and `Finset.injOn_insert_erase_iff` shows that such a
  replacement by a point outside the finset does not change injectivity.
* `Finset.sdiff_coe_filter_mem_eq`: removing from a set `U` the points of a finset `S` lying in
  `U` is removing all of `S`.
* `Finset.filter_le_eq_insert_filter_lt`, `Finset.filter_lt_eq_empty_or_exists_filter_le`, and
  `Finset.forall_filter_lt_of_forall_filter_le`: for a ranking `o : ι → α` into a linear order on a
  finite type, `{l | o l ≤ o k}` splits as `insert k {l | o l < o k}` (when `o` is injective),
  every strict initial segment `{l | o l < o k}` is empty or a closed initial segment
  `{l | o l ≤ o m}`, and any property holding on `∅` and on all closed initial segments holds on
  all strict initial segments.
* `Finset.disjoint_of_val_add_val_subset`: if `s.val + t.val ⊆ u.val + v.val` and `u` and `v` are
  disjoint from `X`, then `s` and `t` are disjoint from `X`.
-/

public section

namespace TauCeti

/-- A union of two products of finsets can be rearranged by distributing each product over its
union coordinate. -/
theorem product_union_eq_union_product {α β : Type*} {s s' : Finset α} {t t' : Finset β}
    [DecidableEq α] [DecidableEq β] :
    s ×ˢ t ∪ (s ∪ s') ×ˢ t' = s' ×ˢ t' ∪ s ×ˢ (t ∪ t') := by
  rw [Finset.union_product, Finset.product_union]
  ac_rfl

/-- **The number of nonempty finsets of an `n`-element type is `2ⁿ - 1`.** The `2ⁿ` finsets of an
`n`-element type are the nonempty ones together with the empty finset, so the nonempty ones number
`2ⁿ - 1`. For an infinite type both sides are `0`, by the convention for `Nat.card`. -/
theorem card_nonempty_finset {ι : Type*} :
    Nat.card {S : Finset ι // S.Nonempty} = 2 ^ Nat.card ι - 1 := by
  cases finite_or_infinite ι
  · classical
    let := Fintype.ofFinite ι
    have h : Fintype.card {S : Finset ι // S.Nonempty} = 2 ^ Fintype.card ι - 1 := by
      rw [Fintype.card_subtype]
      simp_rw [← Finset.ne_empty_iff_nonempty]
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_finset]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h]
  · have : Infinite {S : Finset ι // S.Nonempty} :=
      Infinite.of_injective
        (fun i : ι => (⟨{i}, Finset.singleton_nonempty i⟩ : {S : Finset ι // S.Nonempty}))
        (fun a b h => by simpa using congrArg Subtype.val h)
    simp [Nat.card_eq_zero_of_infinite]

/-- Deleting a fixed point `i` from a subset that contains it, and adjoining it to one that does
not. This is the parity-reversing involution of the subsets of `ι` behind
`TauCeti.card_even_card_finset`. -/
private def parityFlip {ι : Type*} [DecidableEq ι] (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

private theorem parityFlip_parityFlip {ι : Type*} [DecidableEq ι] (i : ι) (s : Finset ι) :
    parityFlip i (parityFlip i s) = s := by
  by_cases h : i ∈ s
  · simp [parityFlip, h, Finset.insert_erase h]
  · simp [parityFlip, h, Finset.erase_insert h]

private theorem even_card_parityFlip {ι : Type*} [DecidableEq ι] (i : ι) (s : Finset ι) :
    Even (parityFlip i s).card ↔ ¬ Even s.card := by
  by_cases h : i ∈ s
  · have h1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, h⟩
    simp [parityFlip, h, Finset.card_erase_of_mem h, Nat.even_sub h1]
  · simp [parityFlip, h, Finset.card_insert_of_notMem h, Nat.even_add_one]

/-- **The subsets of even cardinality of a finite type number `2 ^ (n - 1)`.** On a nonempty type
that is half of all `2 ^ n` subsets: deleting a fixed point from the subsets that contain it, and
adjoining it to those that do not, is an involution of the subsets of `ι` reversing the parity of
the cardinality, so the two parities are equinumerous and together exhaust the `2 ^ n` subsets. The
empty type is the exception to that halving, and is covered separately: it has no fixed point to
flip, and its lone subset `∅` is even with no odd subset to pair it with, so the two parities are
not equinumerous there — but `2 ^ (0 - 1) = 1` counts that one even subset all the same, which is
why the statement needs no nonemptiness hypothesis. (Its odd counterpart
`TauCeti.card_odd_card_finset` does need one: the empty type has no subset of odd cardinality.) -/
theorem card_even_card_finset {ι : Type*} [Finite ι] :
    Nat.card {S : Finset ι // Even S.card} = 2 ^ (Nat.card ι - 1) := by
  classical
  let _ := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hne
  · rw [Nat.card_eq_zero.mpr (Or.inl hι), Nat.zero_sub, pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun _ _ => Subtype.ext (Finset.ext fun x => (hι.false x).elim)⟩, ⟨⟨∅, by simp⟩⟩⟩
  obtain ⟨i⟩ := hne
  have hbij : (Finset.univ.filter fun s : Finset ι => Even s.card).card
      = (Finset.univ.filter fun s : Finset ι => ¬ Even s.card).card := by
    refine Finset.card_bij' (fun s _ => parityFlip i s) (fun s _ => parityFlip i s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact fun hcon => (even_card_parityFlip i s).mp hcon hs
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact (even_card_parityFlip i s).mpr hs
    · exact fun s _ => parityFlip_parityFlip i s
    · exact fun s _ => parityFlip_parityFlip i s
  have htot : (Finset.univ.filter fun s : Finset ι => Even s.card).card
      + (Finset.univ.filter fun s : Finset ι => ¬ Even s.card).card = 2 ^ Fintype.card ι := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset]
  have hpow := (mul_pow_sub_one (Fintype.card_pos_iff.mpr ⟨i⟩).ne' (2 : ℕ)).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
  omega

/-- **Exactly half the subsets of a nonempty finite type have odd cardinality**, the other half of
`TauCeti.card_even_card_finset`. -/
theorem card_odd_card_finset {ι : Type*} [Finite ι] [Nonempty ι] :
    Nat.card {S : Finset ι // Odd S.card} = 2 ^ (Nat.card ι - 1) := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl fun S : Finset ι => Even S.card)
  have := Fintype.ofFinite ι
  rw [Nat.card_sum, TauCeti.card_even_card_finset,
    Nat.card_congr (Equiv.subtypeEquivRight fun S : Finset ι => Nat.not_even_iff_odd),
    Nat.card_eq_fintype_card (α := Finset ι), Fintype.card_finset,
    ← Nat.card_eq_fintype_card (α := ι), ← mul_pow_sub_one Nat.card_pos.ne' (2 : ℕ)] at h
  omega

end TauCeti

namespace Finset

/-- A nonempty type has a nonempty finite subset. -/
instance instNonemptySubtypeNonempty {α : Type*} [Nonempty α] :
    Nonempty {s : Finset α // s.Nonempty} :=
  ‹Nonempty α›.elim fun a ↦ ⟨⟨{a}, singleton_nonempty a⟩⟩

open scoped symmDiff

/-- Every pair in the product of disjoint finsets has distinct coordinates. -/
theorem filter_ne_product_of_disjoint {α : Type*} {s t : Finset α} [DecidableEq α]
    (hst : Disjoint s t) :
    (s ×ˢ t).filter (fun p => p.1 ≠ p.2) = s ×ˢ t :=
  filter_true_of_mem fun _ hp =>
    hst.forall_ne_finset (mem_product.mp hp).1 (mem_product.mp hp).2

/-- A product whose first factor has two elements and whose second factor is nonempty contains a
pair with distinct coordinates. -/
theorem filter_ne_product_nonempty {α : Type*} {s t : Finset α} [DecidableEq α] (hs : 1 < #s)
    (ht : t.Nonempty) : ((s ×ˢ t).filter fun p => p.1 ≠ p.2).Nonempty := by
  obtain ⟨y, hy⟩ := ht
  obtain ⟨x, hx, hxy⟩ := exists_mem_ne hs y
  exact ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩⟩

/-- A rectangle `X ×ˢ Y` of disjoint sets, with sides carrying an `ε`-fraction of the sides of a
block `A ×ˢ B`, carries an `ε²`-fraction of the ordered distinct pairs of the block. -/
theorem sq_mul_card_filter_ne_product_le {α R : Type*} [DecidableEq α] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {ε : R} {A B X Y : Finset α} (hε : 0 ≤ ε)
    (hXY : Disjoint X Y) (hXc : ε * #A ≤ #X) (hYc : ε * #B ≤ #Y) :
    ε ^ 2 * #((A ×ˢ B).filter fun p => p.1 ≠ p.2) ≤
      (#((X ×ˢ Y).filter fun p => p.1 ≠ p.2) : R) := by
  rw [filter_ne_product_of_disjoint hXY, card_product]
  calc ε ^ 2 * (#((A ×ˢ B).filter fun p => p.1 ≠ p.2) : R) ≤ ε ^ 2 * (#A * #B : R) := by
        gcongr
        have hle : #((A ×ˢ B).filter fun p => p.1 ≠ p.2) ≤ #A * #B :=
          (card_filter_le _ _).trans (card_product A B).le
        exact_mod_cast Nat.mono_cast hle
    _ = ε * ((ε * #A) * #B) := by rw [sq]; simp only [mul_assoc]
    _ = ε * ((#A * ε) * #B) := by rw [(Nat.cast_commute #A ε).eq]
    _ = (ε * #A) * (ε * #B) := by simp only [mul_assoc]
    _ ≤ #X * #Y := mul_le_mul hXc hYc (mul_nonneg hε (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by push_cast; rfl

/-- A finset has at most `#s ^ 2` ordered pairs of distinct elements. -/
theorem card_offDiag_le_sq {α : Type*} (s : Finset α) : #s.offDiag ≤ #s ^ 2 := by
  rw [offDiag_card, sq]
  exact Nat.sub_le _ _

/-- Subtraction sends off-diagonal pairs to the nonzero elements of a finite group. -/
theorem mapsTo_sub_offDiag_erase_zero {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]
    (A : Finset G) :
    Set.MapsTo (fun p : G × G => p.1 - p.2) A.offDiag (univ.erase (0 : G) : Finset G) := by
  intro p hp
  rw [mem_coe, mem_offDiag] at hp
  simpa [sub_eq_zero] using hp.2.2

/-- Counting the pairs with distinct coordinates in `s ×ˢ t` by their first coordinate: each
`u ∈ s` is paired with the elements of `t` other than `u`. -/
theorem card_filter_ne_product {α : Type*} [DecidableEq α] (s t : Finset α) :
    #{p ∈ s ×ˢ t | p.1 ≠ p.2} = ∑ u ∈ s, #(t.erase u) := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← card_filter, filter_ne]

/-- Exchanging the two factors of a product preserves the number of pairs with distinct
coordinates. -/
theorem card_filter_ne_product_comm {α : Type*} [DecidableEq α] (s t : Finset α) :
    #{p ∈ t ×ˢ s | p.1 ≠ p.2} = #{p ∈ s ×ˢ t | p.1 ≠ p.2} := by
  apply card_equiv (Equiv.prodComm α α)
  simp [and_comm, ne_comm]

/-- If `t` has at least two elements, then pairs with distinct coordinates make up at least half
of `s ×ˢ t`. -/
theorem card_mul_card_le_two_mul_card_filter_ne_product {α : Type*} [DecidableEq α]
    (s t : Finset α) (ht : 2 ≤ #t) : #s * #t ≤ 2 * #{p ∈ s ×ˢ t | p.1 ≠ p.2} := by
  have hle : #s * (#t - 1) ≤ #{p ∈ s ×ˢ t | p.1 ≠ p.2} := by
    rw [card_filter_ne_product, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun u _ ↦ card_sub_one_le_card_erase
  calc #s * #t ≤ #s * (2 * (#t - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (#s * (#t - 1)) := Nat.mul_left_comm _ _ _
    _ ≤ 2 * #{p ∈ s ×ˢ t | p.1 ≠ p.2} := Nat.mul_le_mul_left _ hle

/-- If `s` is contained in `t` or disjoint from it, then for `s' ⊆ s` and `t' ⊆ t` the pairs with
distinct coordinates in `s' ×ˢ t'` are at most a `#s' / #s`-fraction of those in `s ×ˢ t`. For
overlapping `s ⊄ t` this can fail: take `s = {a, b}`, `t = {b, c}`, `s' = {a}` and `t' = t`. -/
theorem card_filter_ne_product_mul_card_le {α : Type*} [DecidableEq α] {s t s' t' : Finset α}
    (hst : s ⊆ t ∨ Disjoint s t) (hs' : s' ⊆ s) (ht' : t' ⊆ t) :
    #{p ∈ s' ×ˢ t' | p.1 ≠ p.2} * #s ≤ #s' * #{p ∈ s ×ˢ t | p.1 ≠ p.2} := by
  obtain hst | hst := hst
  · -- Each `u ∈ s'` has at most `#t - 1` partners in `t' ⊆ t`.
    have h₁ : #{p ∈ s' ×ˢ t' | p.1 ≠ p.2} ≤ #s' * (#t - 1) := by
      rw [card_filter_ne_product, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun u hu ↦
        (card_erase_of_mem (hst (hs' hu))) ▸ card_le_card (erase_subset_erase u ht')
    have h₂ : #{p ∈ s ×ˢ t | p.1 ≠ p.2} = #s * (#t - 1) := by
      rw [card_filter_ne_product, sum_congr rfl fun u hu ↦ card_erase_of_mem (hst hu), sum_const,
        smul_eq_mul]
    rw [h₂, ← mul_assoc, mul_right_comm]
    exact Nat.mul_le_mul_right _ h₁
  · rw [filter_ne_product_of_disjoint (hst.mono hs' ht'), filter_ne_product_of_disjoint hst,
      card_product, card_product, mul_right_comm, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card ht'))

/-- **The symmetric difference and the intersection account for both cardinalities.** The
symmetric difference is the union minus the intersection, and the union and the intersection
together have the two cardinalities as their total. -/
theorem card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hsub : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
  have hcard : (s ∆ t).card = (s ∪ t).card - (s ∩ t).card := by
    rw [symmDiff_eq_sup_sdiff_inf, card_sdiff,
      inter_eq_left.2 hsub]
  have hunion := card_union_add_card_inter s t
  have hle : (s ∩ t).card ≤ (s ∪ t).card := card_le_card hsub
  omega

/-- **A symmetric difference has even cardinality exactly when its two arguments have the same
cardinality parity.** -/
@[simp]
theorem even_card_symmDiff_iff {α : Type*} [DecidableEq α] (s t : Finset α) :
    Even (s ∆ t).card ↔ (Even s.card ↔ Even t.card) := by
  have h := card_symmDiff_add_two_mul_card_inter s t
  simp only [Nat.even_iff]
  omega

/-- The symmetric difference with a singleton removes its element if it is present and inserts it
otherwise. -/
theorem symmDiff_singleton {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s ∆ {a} = if a ∈ s then s.erase a else insert a s := by
  ext x
  by_cases ha : a ∈ s <;> simp [mem_symmDiff, ha] <;> aesop

/-- If inserting `a` into a finite set changes the function `f` by `c` or `-c`, then so does
flipping `a`, that is, inserting or removing it. -/
theorem apply_symmDiff_singleton_eq_add_or_sub {α G : Type*} [DecidableEq α] [AddGroup G]
    {f : Finset α → G} {a : α} {c : G}
    (hf : ∀ s, a ∉ s → f (insert a s) = f s + c ∨ f (insert a s) = f s - c) (s : Finset α) :
    f (s ∆ {a}) = f s + c ∨ f (s ∆ {a}) = f s - c := by
  rw [symmDiff_singleton]
  split_ifs with ha
  · have h := hf _ (notMem_erase a s)
    rw [insert_erase ha] at h
    exact h.symm.imp (fun h ↦ sub_eq_iff_eq_add.mp h.symm) fun h ↦ eq_sub_of_add_eq h.symm
  · exact hf s ha

/-- Inserting or removing an element changes the cardinality of a finite set by one. -/
theorem card_symmDiff_singleton_eq_add_one_or_eq_add_one {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α) :
    (s ∆ {a}).card = s.card + 1 ∨ s.card = (s ∆ {a}).card + 1 := by
  rw [symmDiff_singleton]
  split_ifs with ha
  · exact .inr (card_erase_add_one ha).symm
  · exact .inl (card_insert_of_notMem ha)

/-- Flipping `a` enlarges a finite set exactly when `a` is not in it. -/
@[simp]
theorem card_lt_card_symmDiff_singleton_iff {α : Type*} [DecidableEq α] {s : Finset α} {a : α} :
    s.card < (s ∆ {a}).card ↔ a ∉ s := by
  by_cases ha : a ∈ s <;> simp [symmDiff_singleton, ha]

/-- Flipping `a` shrinks a finite set exactly when `a` is in it. -/
@[simp]
theorem card_symmDiff_singleton_lt_card_iff {α : Type*} [DecidableEq α] {s : Finset α} {a : α} :
    (s ∆ {a}).card < s.card ↔ a ∈ s := by
  by_cases ha : a ∈ s
  · simpa [symmDiff_singleton, ha] using ⟨a, ha⟩
  · simp [symmDiff_singleton, ha]

/-- Every element of the pair `{a, b}`, as a subtype, is `a` or `b`. -/
theorem eq_or_eq_of_mem_pair {α : Type*} [DecidableEq α] {a b : α} (c : ({a, b} : Finset α)) :
    c = ⟨a, mem_insert_self a {b}⟩ ∨ c = ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩ := by
  rcases mem_insert.1 c.property with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (mem_singleton.1 h))

/-- A transposition fixes the pair it transposes. -/
theorem map_swap_pair {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).map (Equiv.swap a b).toEmbedding = {a, b} := by
  simp [pair_comm]

/-- A transposition moves a pair along its first index, provided the second index is fixed. -/
theorem map_swap_pair_right {α : Type*} [DecidableEq α] {a b c : α} (hca : c ≠ a) (hcb : c ≠ b) :
    ({b, c} : Finset α).map (Equiv.swap a b).toEmbedding = {a, c} := by
  simp [Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- **A transposition fixes a finset exactly when the two transposed points have the same
membership.** -/
theorem map_swap_eq_self_iff {α : Type*} [DecidableEq α] (a b : α) (s : Finset α) :
    s.map (Equiv.swap a b).toEmbedding = s ↔ (a ∈ s ↔ b ∈ s) := by
  constructor
  · intro h
    have ha := Finset.ext_iff.1 h a
    rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left] at ha
    exact ha.symm
  · intro h
    ext x
    rw [mem_map_equiv, Equiv.symm_swap]
    rcases eq_or_ne x a with rfl | hx
    · rw [Equiv.swap_apply_left]
      exact h.symm
    · rcases eq_or_ne x b with rfl | hx'
      · rw [Equiv.swap_apply_right]
        exact h
      · rw [Equiv.swap_apply_of_ne_of_ne hx hx']

/-- A function on finsets is invariant under relabelling by a transposition `Equiv.swap a b` if
and only if inserting `a` or `b` into any finset avoiding both yields the same value. -/
theorem comp_finsetCongr_swap_eq_self_iff {α : Type*} {β : Sort*} [DecidableEq α]
    (f : Finset α → β) (a b : α) :
    f ∘ (Equiv.swap a b).finsetCongr = f ↔
      ∀ s : Finset α, a ∉ s → b ∉ s → f (insert a s) = f (insert b s) := by
  have hmap {x y : α} {s : Finset α} (hx : x ∉ s) (hy : y ∉ s) :
      (insert x s).map (Equiv.swap x y).toEmbedding = insert y s := by
    rw [map_insert, Equiv.coe_toEmbedding, Equiv.swap_apply_left,
      (map_swap_eq_self_iff x y s).mpr (by simp [hx, hy])]
  refine ⟨fun h s ha hb ↦ ?_, fun h ↦ funext fun T ↦ ?_⟩
  · have hs := congrFun h (insert a s)
    simp only [Function.comp_apply, Equiv.finsetCongr_apply, hmap ha hb] at hs
    exact hs.symm
  · simp only [Function.comp_apply, Equiv.finsetCongr_apply]
    have hmixed {x y : α}
        (hxy : ∀ s : Finset α, x ∉ s → y ∉ s → f (insert x s) = f (insert y s))
        (hx : x ∈ T) (hy : y ∉ T) : f (T.map (Equiv.swap x y).toEmbedding) = f T := by
      have hx' : x ∉ T.erase x := notMem_erase x T
      have hy' : y ∉ T.erase x := fun h' ↦ hy (mem_of_mem_erase h')
      conv_lhs => rw [← insert_erase hx]
      rw [hmap hx' hy']
      conv_rhs => rw [← insert_erase hx]
      exact (hxy (T.erase x) hx' hy').symm
    by_cases hmem : a ∈ T ↔ b ∈ T
    · rw [(map_swap_eq_self_iff a b T).mpr hmem]
    · by_cases ha : a ∈ T
      · exact hmixed h ha fun hb ↦ hmem ⟨fun _ ↦ hb, fun _ ↦ ha⟩
      · rw [Equiv.swap_comm]
        exact hmixed (fun s hb' ha' ↦ (h s ha' hb').symm) (by tauto) ha

/-- A pair whose first coordinate is neither transposed point lies in a finset of pairs with
the first coordinates transposed exactly when it lies in the finset. -/
theorem mem_map_swap_prodCongr_refl_iff_of_ne {α β : Type*} [DecidableEq α] {a b : α}
    (s : Finset (α × β)) {p : α × β} (ha : p.1 ≠ a) (hb : p.1 ≠ b) :
    p ∈ s.map ((Equiv.swap a b).prodCongr (Equiv.refl β)).toEmbedding ↔ p ∈ s := by
  rcases p with ⟨x, y⟩
  simp only [mem_map_equiv, Equiv.prodCongr_symm, Equiv.symm_swap, Equiv.refl_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- A pair lies in a finset of pairs with the first coordinates transposed exactly when the pair
with its first coordinate transposed lies in the finset. -/
theorem mk_mem_map_swap_prodCongr_refl_iff {α β : Type*} [DecidableEq α] (a b : α)
    (s : Finset (α × β)) (x : α) (y : β) :
    (x, y) ∈ s.map ((Equiv.swap a b).prodCongr (Equiv.refl β)).toEmbedding ↔
      (Equiv.swap a b x, y) ∈ s := by
  simp only [mem_map_equiv, Equiv.prodCongr_symm, Equiv.symm_swap, Equiv.refl_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]

/-- Membership in a transposed finset with the two transposed points toggled. -/
theorem mem_map_swap_symmDiff_pair_iff {α : Type*} [DecidableEq α] (a b : α) (s : Finset α)
    (x : α) :
    x ∈ s.map (Equiv.swap a b).toEmbedding ∆ ({a, b} : Finset α) ↔
      (Equiv.swap a b x ∈ s ↔ x ≠ a ∧ x ≠ b) := by
  simp only [mem_symmDiff, mem_map_equiv, Equiv.symm_swap, mem_insert, mem_singleton]
  grind

/-- **Transposing two points of a finset and toggling both is an involution.** -/
theorem involutive_map_swap_symmDiff_pair {α : Type*} [DecidableEq α] (a b : α) :
    Function.Involutive fun s : Finset α => s.map (Equiv.swap a b).toEmbedding ∆ {a, b} := by
  intro s
  ext x
  simp only [mem_map_swap_symmDiff_pair_iff, Equiv.swap_apply_self]
  grind

/-- **Transposing two points of a finset and toggling both fixes it exactly when the two points
have opposite membership.** -/
theorem map_swap_symmDiff_pair_eq_self_iff {α : Type*} [DecidableEq α] (a b : α) (s : Finset α) :
    s.map (Equiv.swap a b).toEmbedding ∆ ({a, b} : Finset α) = s ↔ (a ∈ s ↔ b ∉ s) := by
  constructor
  · intro h
    have hb := (mem_map_swap_symmDiff_pair_iff a b s b).symm.trans (Finset.ext_iff.1 h b)
    rw [Equiv.swap_apply_right] at hb
    have hbb : ¬(b ≠ a ∧ b ≠ b) := fun hc => hc.2 rfl
    tauto
  · intro h
    ext x
    rw [mem_map_swap_symmDiff_pair_iff]
    rcases eq_or_ne x a with rfl | hx
    · rw [Equiv.swap_apply_left]
      have hxx : ¬(x ≠ x ∧ x ≠ b) := fun hc => hc.1 rfl
      tauto
    · rcases eq_or_ne x b with rfl | hx'
      · rw [Equiv.swap_apply_right]
        have hxx : ¬(x ≠ a ∧ x ≠ x) := fun hc => hc.2 rfl
        tauto
      · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
        tauto

/-- Let `A₀, B₀` and `S, F₀` be two partitions of the same elements into two disjoint finsets.
Suppose that, away from the exceptional elements (those satisfying `q`), the finsets `A`, `B` and
`F` agree with `A₀`, `B₀` and `F₀`, that `S` contains no exceptional element, and that at the
exceptional elements `A` and `B` contain exactly the elements of `F`, without overlap. Then
`A, B` and `S, F` partition the same elements. -/
theorem union_eq_union_and_disjoint_and_disjoint_of_repartition {α : Type*} [DecidableEq α]
    (q : α → Prop) {A B S F A₀ B₀ F₀ : Finset α}
    (hrep : S ∪ F₀ = A₀ ∪ B₀) (hSF : Disjoint S F₀) (hAB : Disjoint A₀ B₀)
    (hA : ∀ p, ¬q p → (p ∈ A ↔ p ∈ A₀)) (hB : ∀ p, ¬q p → (p ∈ B ↔ p ∈ B₀))
    (hF : ∀ p, ¬q p → (p ∈ F ↔ p ∈ F₀)) (hS : ∀ p ∈ S, ¬q p)
    (hq : ∀ p, q p → (p ∈ A ∨ p ∈ B ↔ p ∈ F) ∧ ¬(p ∈ A ∧ p ∈ B)) :
    A ∪ B = S ∪ F ∧ Disjoint A B ∧ Disjoint S F := by
  refine ⟨ext fun p => ?_, disjoint_left.mpr fun {p} h₁ h₂ => ?_,
    disjoint_left.mpr fun {p} h₁ h₂ => ?_⟩
  · rw [mem_union, mem_union]
    by_cases hp : q p
    · rw [(hq p hp).1, iff_false_intro fun h => hS p h hp, false_or]
    · rw [hA p hp, hB p hp, hF p hp, ← mem_union, ← mem_union, hrep]
  · by_cases hp : q p
    · exact (hq p hp).2 ⟨h₁, h₂⟩
    · exact disjoint_left.mp hAB ((hA p hp).mp h₁) ((hB p hp).mp h₂)
  · exact disjoint_left.mp hSF h₁ ((hF p (hS p h₁)).mp h₂)

/-- The two coordinates of every element of a finite set of natural-number pairs lie below a
common bound. -/
theorem exists_nat_prod_lt (I : Finset (ℕ × ℕ)) :
    ∃ n : ℕ, ∀ p ∈ I, p.1 < n ∧ p.2 < n := by
  refine ⟨(I.sup fun p ↦ max p.1 p.2) + 1, fun p hp ↦ ?_⟩
  have hle := le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hp
  omega

/-- A permutation of `ℕ` that fixes a finite set `I` pointwise and carries a finite set `J`,
disjoint from `I`, past `n`. -/
theorem exists_perm_eqOn_le_apply (I J : Finset ℕ) (hIJ : Disjoint I J) (n : ℕ) :
    ∃ ρ : Equiv.Perm ℕ, (∀ i ∈ I, ρ i = i) ∧ ∀ j ∈ J, n ≤ ρ j := by
  classical
  -- shift `J` by `N`, large enough to clear both `n` and everything in `I`
  set N : ℕ := n + (I ∪ J).sup id + 1
  let g : ↥(I ∪ J) → ℕ := fun x => if (x : ℕ) ∈ I then x else x + N
  -- every element of `J` is sent past `N`, hence past everything in `I ∪ J`
  have hbig : ∀ x : ↥(I ∪ J), (x : ℕ) < N := fun x => by
    have := le_sup (f := id) x.property
    simp only [id] at this; omega
  have hg : Function.Injective g := by
    intro x y hxy
    simp only [g] at hxy
    apply Subtype.ext
    have hx := hbig x
    have hy := hbig y
    split_ifs at hxy <;> omega
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥(I ∪ J) => (x : ℕ)) g
    Subtype.val_injective hg
  refine ⟨ρ, fun i hi => ?_, fun j hj => ?_⟩
  · have := hρ ⟨i, mem_union_left _ hi⟩
    simpa [g, hi] using this
  · have hjI : j ∉ I := disjoint_right.mp hIJ hj
    have := hρ ⟨j, mem_union_right _ hj⟩
    simp only [g, hjI, ite_false] at this
    rw [this]; omega

/-- For finite index sets `tA ⊆ S ×ˢ S` and `tB ⊆ S' ×ˢ S'` with `S`, `S'` disjoint, and every
cutoff `n`, some permutation of `ℕ` fixes every index of `tA` and moves both coordinates of every
index of `tB` to at least `n`. -/
theorem exists_perm_prod_fix_and_le {S S' : Set ℕ} (hd : Disjoint S S')
    {tA tB : Finset (ℕ × ℕ)} (htA : ↑tA ⊆ S ×ˢ S) (htB : ↑tB ⊆ S' ×ˢ S') (n : ℕ) :
    ∃ ρ : Equiv.Perm ℕ, (∀ p ∈ tA, (ρ p.1, ρ p.2) = p) ∧ ∀ p ∈ tB, n ≤ ρ p.1 ∧ n ≤ ρ p.2 := by
  classical
  have hmem : ∀ {t : Finset (ℕ × ℕ)} {T : Set ℕ}, ↑t ⊆ T ×ˢ T →
      ∀ i ∈ t.image Prod.fst ∪ t.image Prod.snd, i ∈ T := by
    intro t T ht i hi
    simp only [mem_union, mem_image] at hi
    rcases hi with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (ht (mem_coe.2 hp)).1
    · exact (ht (mem_coe.2 hp)).2
  obtain ⟨ρ, hρI, hρJ⟩ := (tA.image Prod.fst ∪ tA.image Prod.snd).exists_perm_eqOn_le_apply
    (tB.image Prod.fst ∪ tB.image Prod.snd) (disjoint_left.2 fun i hi hj ↦
      Set.disjoint_left.mp hd (hmem htA i hi) (hmem htB i hj)) n
  refine ⟨ρ, fun p hp ↦ ?_, fun p hp ↦ ⟨?_, ?_⟩⟩
  · rw [hρI _ (mem_union_left _ (mem_image_of_mem _ hp)),
      hρI _ (mem_union_right _ (mem_image_of_mem _ hp))]
  · exact hρJ _ (mem_union_left _ (mem_image_of_mem _ hp))
  · exact hρJ _ (mem_union_right _ (mem_image_of_mem _ hp))

/-- A double sum over a chain `a ≤ b ≤ c`, summed first over `b` and then over `c`, can instead
be summed first over `c` and then over the interval of possible `b`. -/
theorem sum_filter_le_sum_filter_le {α M : Type*} [Fintype α] [LE α] [DecidableLE α]
    [AddCommMonoid M] (a : α) (f : α → α → M) :
    ∑ b ∈ univ.filter (a ≤ ·), ∑ c ∈ univ.filter (b ≤ ·), f b c =
      ∑ c, ∑ b ∈ univ.filter (fun b => a ≤ b ∧ b ≤ c), f b c :=
  sum_comm' fun _ _ => by simp

/-- Summing `(∑ j ∈ s, (a i j + a j i)) * f i` over `i ∈ s` separates into the double sums of
`a i j * f i` and `a i j * f j`. -/
theorem sum_sum_add_swap_mul {α R : Type*} [NonUnitalNonAssocSemiring R] (s : Finset α)
    (a : α → α → R) (f : α → R) :
    ∑ i ∈ s, (∑ j ∈ s, (a i j + a j i)) * f i =
      (∑ i ∈ s, ∑ j ∈ s, a i j * f i) + ∑ i ∈ s, ∑ j ∈ s, a i j * f j := by
  simp only [sum_add_distrib, add_mul, sum_mul]
  rw [sum_comm (f := fun i j ↦ a i j * f j)]

/-- Let `m` be a lower bound of `s`. The positions of `s` other than `m`, up to a position `y`,
contain every position of `s` between two of them. -/
theorem convex_filter_erase_le {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α]
    {s : Finset α} {m : α}
    (hmin : ∀ z ∈ s, m ≤ z) (y : α) :
    ∀ a ∈ {z ∈ s.erase m | z ≤ y}, ∀ c ∈ {z ∈ s.erase m | z ≤ y}, ∀ b ∈ s,
      a < b → b < c → b ∈ {z ∈ s.erase m | z ≤ y} := by
  intro a ha c hc b hb hab hbc
  simp only [mem_filter, mem_erase] at ha hc ⊢
  exact ⟨⟨((hmin a ha.1.2).trans_lt hab).ne', hb⟩, hbc.le.trans hc.2⟩

/-- **The alternating sum over the subsets of a finset** is `1` for the empty finset and `0`
otherwise, in an arbitrary ring. Mathlib's `Finset.sum_powerset_neg_one_pow_card` is the case of
the integers. -/
@[simp]
theorem sum_powerset_neg_one_pow_card_of_ring {α R : Type*} [DecidableEq α] [Ring R]
    (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : R) ^ t.card = if s = ∅ then 1 else 0 := by
  have := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := s))
  push_cast at this
  exact this

/-- **A telescoping signed sum over the subsets of `P` vanishes.** If, for each `i ∈ P` and each
`t ⊆ P` not containing `i`, `g i t = g i (insert i t) + h i (insert i t)` (so adjoining `i`
lowers the summand `g i` by `h i`), then
`∑_{T ⊆ P} (-1)^{|T|} (∑_{i ∈ P} g i T + ∑_{i ∈ T} h i T) = 0`: for fixed `i`, the sets `T ∌ i`
and `T ∪ {i}` cancel in pairs. -/
theorem sum_powerset_neg_one_pow_mul_eq_zero {ι R : Type*} [DecidableEq ι] [Ring R]
    (P : Finset ι) (g h : ι → Finset ι → R)
    (hstep : ∀ i ∈ P, ∀ t ∈ (P.erase i).powerset, g i t = g i (insert i t) + h i (insert i t)) :
    ∑ T ∈ P.powerset, (-1 : R) ^ T.card * (∑ i ∈ P, g i T + ∑ i ∈ T, h i T) = 0 := by
  have hT : ∀ T ∈ P.powerset, (-1 : R) ^ T.card * (∑ i ∈ P, g i T + ∑ i ∈ T, h i T) =
      ∑ i ∈ P, (-1 : R) ^ T.card * (g i T + if i ∈ T then h i T else 0) := fun T hT ↦ by
    rw [← mul_sum, sum_add_distrib, sum_ite_mem,
      inter_eq_right.mpr (mem_powerset.mp hT)]
  rw [sum_congr rfl hT, sum_comm]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase i P),
    ← sum_add_distrib]
  refine sum_eq_zero fun t ht ↦ ?_
  have hit : i ∉ t := fun h ↦ notMem_erase i P (mem_powerset.mp ht h)
  simp only [hit, mem_insert_self, ↓reduceIte, card_insert_of_notMem hit,
    hstep i hi t ht]
  noncomm_ring

/-- **The Möbius function of the Boolean lattice, measured from the bottom.** The sets between `s`
and `t` are `s ∪ u` for `u ⊆ t \ s`, so the signed sum `∑_{s ⊆ u ⊆ t} (-1)^{|u| - |s|}` is the
alternating sum over the subsets of `t \ s`: it is `1` if `s = t` and `0` otherwise. -/
@[simp]
theorem sum_Icc_neg_one_pow_card_sub_card_left {α R : Type*} [DecidableEq α] [Ring R]
    (s t : Finset α) :
    ∑ u ∈ Icc s t, (-1 : R) ^ (u.card - s.card) = if s = t then 1 else 0 := by
  by_cases hst : s ⊆ t
  · have hdisj : ∀ u ∈ (t \ s).powerset, Disjoint s u := fun u hu =>
      disjoint_sdiff.mono_right (mem_powerset.1 hu)
    rw [sum_Icc_eq_sum_powerset_sdiff hst]
    have hcond : t \ s = ∅ ↔ s = t := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => subset_antisymm hst h, fun h => h ▸ subset_rfl⟩
    rw [sum_congr rfl fun u hu => by
      rw [card_union_of_disjoint (hdisj u hu), Nat.add_sub_cancel_left],
      sum_powerset_neg_one_pow_card_of_ring]
    exact if_congr hcond rfl rfl
  · rw [Icc_eq_empty hst, sum_empty, ite_eq_right_iff.2 fun h => absurd h.le hst]

/-- **The Möbius function of the Boolean lattice, measured from the top.** The signed sum
`∑_{s ⊆ u ⊆ t} (-1)^{|t| - |u|}` is `1` if `s = t` and `0` otherwise: its terms differ from those
of `Finset.sum_Icc_neg_one_pow_card_sub_card_left` by the common sign `(-1)^{|t| - |s|}`. -/
@[simp]
theorem sum_Icc_neg_one_pow_card_sub_card_right {α R : Type*} [DecidableEq α] [Ring R]
    (s t : Finset α) :
    ∑ u ∈ Icc s t, (-1 : R) ^ (t.card - u.card) = if s = t then 1 else 0 := by
  have hsign (a b : ℕ) :
      (-1 : R) ^ a = (-1) ^ (a + b) * (-1) ^ b := by
    rw [← pow_add]
    apply neg_one_pow_congr
    grind
  have hterm : ∀ u ∈ Icc s t, (-1 : R) ^ (t.card - u.card) =
      (-1) ^ (t.card - s.card) * (-1) ^ (u.card - s.card) := fun u hu => by
    obtain ⟨hsu, hut⟩ := mem_Icc.1 hu
    have hs := card_le_card hsu
    have ht := card_le_card hut
    rw [← (tsub_add_tsub_cancel ht hs)]
    exact hsign _ _
  rw [sum_congr rfl hterm, ← mul_sum, sum_Icc_neg_one_pow_card_sub_card_left]
  split_ifs with h <;> simp [h]

/-- Interchanging a double sum over `S ∈ U.powerset` and `T ∈ S.powerset` gives a sum over
`T ∈ U.powerset` and `S ∈ Icc T U`. -/
theorem sum_powerset_sum_powerset_eq_sum_powerset_sum_Icc {α M : Type*} [DecidableEq α]
    [AddCommMonoid M] (U : Finset α) (g : Finset α → Finset α → M) :
    (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, g S T) =
      ∑ T ∈ U.powerset, ∑ S ∈ Icc T U, g S T := by
  refine sum_comm' (t' := U.powerset) (s' := fun T ↦ Icc T U) ?_
  intro S T
  simp only [mem_powerset, mem_Icc]
  exact ⟨fun ⟨hSU, hTS⟩ ↦ ⟨⟨hTS, hSU⟩, hTS.trans hSU⟩, fun ⟨⟨hTS, hSU⟩, _⟩ ↦ ⟨hSU, hTS⟩⟩

/-- **Inserting a new element and deleting an existing element of an ordered finset in either order
gives opposite Koszul signs.** For `c ∉ s` and `k ∈ s` in a linear order, the sign of inserting `c`
into `s` and then deleting `k` is the opposite of the sign of deleting `k` from `s` and then
inserting `c`. -/
theorem neg_one_pow_card_filter_lt_mul_insert {α R : Type*} [LinearOrder α] [Monoid R]
    [HasDistribNeg R]
    {s : Finset α} {c k : α} (hc : c ∉ s) (hk : k ∈ s) :
    (-1 : R) ^ ({j ∈ s | j < c}).card * (-1) ^ ({j ∈ insert c s | j < k}).card =
      -((-1) ^ ({j ∈ s | j < k}).card * (-1) ^ ({j ∈ s.erase k | j < c}).card) := by
  have hck : c ≠ k := fun h ↦ hc (h ▸ hk)
  rcases hck.lt_or_gt with h | h
  · have hcs : c ∉ {j ∈ s | j < k} := by simp [hc]
    have hkc : k ∉ {j ∈ s | j < c} := by simp [h.not_gt]
    simp only [filter_insert, h, ↓reduceIte, card_insert_of_notMem hcs, filter_erase,
      erase_eq_of_notMem hkc, pow_succ]
    simp [← pow_add, add_comm]
  · have hkc : k ∈ {j ∈ s | j < c} := mem_filter.2 ⟨hk, h⟩
    simp only [filter_insert, h.not_gt, ↓reduceIte, filter_erase, ← card_erase_add_one hkc,
      pow_succ]
    simp [← pow_add, add_comm]

/-- **Deleting two distinct elements of an ordered finset in either order gives opposite Koszul
signs.** -/
theorem neg_one_pow_card_filter_lt_mul_erase {α R : Type*} [LinearOrder α] [Monoid R]
    [HasDistribNeg R]
    {s : Finset α} {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    (-1 : R) ^ ({k ∈ s | k < i}).card * (-1) ^ ({k ∈ s.erase i | k < j}).card =
      -((-1) ^ ({k ∈ s | k < j}).card * (-1) ^ ({k ∈ s.erase j | k < i}).card) := by
  rcases hij.lt_or_gt with hij | hji
  · have hi' : i ∈ {k ∈ s | k < j} := mem_filter.2 ⟨hi, hij⟩
    have hj' : j ∉ {k ∈ s | k < i} := by simp [hij.not_gt]
    simp only [filter_erase, erase_eq_of_notMem hj', ← card_erase_add_one hi', pow_succ]
    simp [← pow_add, add_comm]
  · have hi' : i ∉ {k ∈ s | k < j} := by simp [hji.not_gt]
    have hj' : j ∈ {k ∈ s | k < i} := mem_filter.2 ⟨hj, hji⟩
    simp only [filter_erase, erase_eq_of_notMem hi', ← card_erase_add_one hj', pow_succ]
    simp [← pow_add, add_comm]

/-- **Inserting two distinct new elements into an ordered finset in either order gives opposite
Koszul signs.** -/
theorem neg_one_pow_card_filter_lt_mul_insert_insert {α R : Type*} [LinearOrder α] [Monoid R]
    [HasDistribNeg R] {s : Finset α} {i j : α} (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j) :
    (-1 : R) ^ ({k ∈ s | k < i}).card * (-1) ^ ({k ∈ insert i s | k < j}).card =
      -((-1) ^ ({k ∈ s | k < j}).card * (-1) ^ ({k ∈ insert j s | k < i}).card) := by
  rcases hij.lt_or_gt with hij | hji
  · have hi' : i ∉ {k ∈ s | k < j} := by simp [hi]
    simp only [filter_insert, hij, hij.not_gt, ↓reduceIte, card_insert_of_notMem hi', pow_succ]
    simp [← pow_add, add_comm]
  · have hj' : j ∉ {k ∈ s | k < i} := by simp [hj]
    simp only [filter_insert, hji, hji.not_gt, ↓reduceIte, card_insert_of_notMem hj', pow_succ]
    simp [← pow_add, add_comm]

/-- **The Koszul signs of the two elements of a two-element ordered finset cancel**: no element lies
below the smaller one and one lies below the larger, so the signed sum
`∑ i ∈ s, (-1) ^ #{j ∈ s | j < i} • x` is `x - x = 0`. -/
theorem sum_neg_one_pow_card_filter_lt_zsmul_eq_zero_of_card_eq_two {α M : Type*} [LinearOrder α]
    [AddCommGroup M] {s : Finset α} (hs : s.card = 2) (x : M) :
    ∑ i ∈ s, (-1 : ℤ) ^ ({j ∈ s | j < i}).card • x = 0 := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs
  rw [sum_pair hab, filter_insert, filter_insert]
  rcases hab.lt_or_gt with h | h <;> simp [h, h.not_gt, filter_singleton]

/-- Splitting a finset of a linear order at one of its elements: the elements below it and the
elements above it account for all the others. -/
theorem card_filter_lt_add_card_filter_gt_add_one {α : Type*} [LinearOrder α] {s : Finset α} {t : α}
    (ht : t ∈ s) : #{x ∈ s | x < t} + #{x ∈ s | t < x} + 1 = #s := by
  rw [← card_erase_add_one ht,
    ← card_filter_add_card_filter_not (s := s.erase t) (p := fun x ↦ x < t)]
  have h₁ : {x ∈ s | x < t} = {x ∈ s.erase t | x < t} := by
    ext x; simp only [mem_filter, mem_erase]; grind
  have h₂ : {x ∈ s | t < x} = {x ∈ s.erase t | ¬ x < t} := by
    ext x; simp only [mem_filter, mem_erase]; grind
  rw [h₁, h₂]

/-- Splitting a finset of a linear order at a point outside it: the elements below it and the
elements above it account for all of them. -/
theorem card_filter_lt_add_card_filter_gt_of_notMem {α : Type*} [LinearOrder α] {s : Finset α}
    {t : α} (ht : t ∉ s) : #{x ∈ s | x < t} + #{x ∈ s | t < x} = #s := by
  rw [← card_filter_add_card_filter_not (s := s) (p := fun x ↦ x < t)]
  congr 2
  refine filter_congr fun x hx ↦ ?_
  have : x ≠ t := fun h ↦ ht (h ▸ hx)
  rw [not_lt]
  exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h this.symm⟩

/-- If an integer `d` cancels the cardinality of a finset `s`, then `d + 1` cancels the cardinality
of `s` with one of its elements removed. -/
theorem add_one_add_card_erase_eq_zero {α : Type*} [DecidableEq α] {s : Finset α} {t : α}
    (ht : t ∈ s) {d : ℤ} (hd : d + #s = 0) : d + 1 + #(s.erase t) = 0 := by
  have := card_erase_add_one ht
  omega

/-- An integer cancels the cardinality of the image of a finset under an injective map exactly when
it cancels the cardinality of the finset. -/
theorem add_card_image_eq_zero_iff {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s : Finset α} {d : ℤ} : d + #(s.image f) = 0 ↔ d + #s = 0 := by
  rw [card_image_of_injective s hf]

/-- If an integer `d` cancels the cardinality of a finset `s` of a linear order, then splitting `s`
at one of its elements `t`, the negated cardinalities of the elements below and above `t` add up to
`d + 1`. -/
theorem neg_card_filter_lt_add_neg_card_filter_gt {α : Type*} [LinearOrder α] {s : Finset α}
    {t : α} (ht : t ∈ s) {d : ℤ} (hd : d + #s = 0) :
    -(#{x ∈ s | x < t} : ℤ) + -(#{x ∈ s | t < x} : ℤ) = d + 1 := by
  have := card_filter_lt_add_card_filter_gt_add_one ht
  omega

section Key

variable {ι α : Type*} {s : Finset ι} {f : ι → α}

/-- An element `b` of `s` with a larger key than `a` has fewer elements of `s` with a larger key
than itself: it comes earlier than `a` in the decreasing order of the keys `f`. -/
theorem card_filter_apply_lt_lt_card_filter_apply_lt [Preorder α] [DecidableLT α] {a b : ι}
    (hb : b ∈ s) (h : f a < f b) : #{c ∈ s | f b < f c} < #{c ∈ s | f a < f c} := by
  refine card_lt_card ((ssubset_iff_of_subset fun c hc ↦ ?_).2 ⟨b, mem_filter.2 ⟨hb, h⟩, ?_⟩)
  · rw [mem_filter] at hc ⊢
    exact ⟨hc.1, h.trans hc.2⟩
  · exact fun hb' ↦ lt_irrefl _ (mem_filter.1 hb').2

/-- The position `#{c ∈ s | f a < f c}` of an element `a` of `s` in the decreasing order of the
keys `f` is less than the size of `s`. -/
theorem card_filter_apply_lt_lt_card [Preorder α] [DecidableLT α] {a : ι} (ha : a ∈ s) :
    #{c ∈ s | f a < f c} < #s :=
  card_lt_card (filter_ssubset.2 ⟨a, ha, lt_irrefl _⟩)

/-- For keys `f` injective on `s`, the elements of `s` have distinct positions
`#{c ∈ s | f a < f c}` in the decreasing order of the keys. -/
theorem injOn_card_filter_apply_lt [LinearOrder α] (hf : Set.InjOn f s) :
    Set.InjOn (fun a ↦ #{c ∈ s | f a < f c}) s := by
  intro a ha b hb hab
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · exact absurd hab (card_filter_apply_lt_lt_card_filter_apply_lt hb h).ne'
  · exact hf ha hb h
  · exact absurd hab (card_filter_apply_lt_lt_card_filter_apply_lt ha h).ne

/-- For keys `f` injective on `s`, every number `j` below the size of `s` is the position
`#{c ∈ s | f a < f c}` of an element `a` of `s` in the decreasing order of the keys. -/
theorem exists_card_filter_apply_lt_eq [LinearOrder α] (hf : Set.InjOn f s) {j : ℕ}
    (hj : j < #s) : ∃ a ∈ s, #{c ∈ s | f a < f c} = j :=
  surjOn_of_injOn_of_card_le (fun a ↦ #{c ∈ s | f a < f c})
    (fun _ ha ↦ mem_coe.2 (mem_range.2 (card_filter_apply_lt_lt_card ha)))
    (injOn_card_filter_apply_lt hf) (by simp) (mem_coe.2 (mem_range.2 hj))

/-- For keys `f` injective on `s` and `a ∈ s`, the elements of `s` with a smaller key than `a`,
those with a larger key and `a` itself make up `s`. -/
theorem card_filter_apply_lt_add_card_filter_apply_gt_add_one [LinearOrder α]
    (hf : Set.InjOn f s) {a : ι} (ha : a ∈ s) :
    #{c ∈ s | f c < f a} + #{c ∈ s | f a < f c} + 1 = #s := by
  have h := card_filter_lt_add_card_filter_gt_add_one (mem_image_of_mem f ha)
  rwa [filter_image, filter_image, card_image_of_injOn (hf.mono (filter_subset _ _)),
    card_image_of_injOn (hf.mono (filter_subset _ _)), card_image_of_injOn hf] at h

end Key

/-- The elements of a finset inside `Ioo a b` that lie below `t` lie in `Ioo a t`. -/
theorem filter_lt_subset_Ioo {α : Type*} [Preorder α] [LocallyFiniteOrder α] {a b t : α}
    {s : Finset α} [DecidablePred (· < t)] (hs : s ⊆ Ioo a b) : {x ∈ s | x < t} ⊆ Ioo a t :=
  fun _ hx ↦ by
    rw [mem_filter] at hx
    exact mem_Ioo.2 ⟨(mem_Ioo.1 (hs hx.1)).1, hx.2⟩

/-- The elements of a finset inside `Ioo a b` that lie above `t` lie in `Ioo t b`. -/
theorem filter_gt_subset_Ioo {α : Type*} [Preorder α] [LocallyFiniteOrder α] {a b t : α}
    {s : Finset α} [DecidablePred (t < ·)] (hs : s ⊆ Ioo a b) : {x ∈ s | t < x} ⊆ Ioo t b :=
  fun _ hx ↦ by
    rw [mem_filter] at hx
    exact mem_Ioo.2 ⟨hx.2, (mem_Ioo.1 (hs hx.1)).2⟩

/-- The elements of a finset above `a` that lie below `t` lie in `Ioo a t`. -/
theorem filter_lt_subset_Ioo_of_subset_Ioi {α : Type*} [Preorder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderTop α] {a t : α} {s : Finset α} [DecidablePred (· < t)] (hs : s ⊆ Ioi a) :
    {x ∈ s | x < t} ⊆ Ioo a t := fun _ hx ↦ by
  rw [mem_filter] at hx
  exact mem_Ioo.2 ⟨mem_Ioi.1 (hs hx.1), hx.2⟩

/-- The elements of a finset that lie above `t` lie in `Ioi t`. -/
theorem filter_gt_subset_Ioi {α : Type*} [Preorder α] [LocallyFiniteOrderTop α] (s : Finset α)
    (t : α) [DecidablePred (t < ·)] : {x ∈ s | t < x} ⊆ Ioi t :=
  fun _ hx ↦ mem_Ioi.2 (mem_filter.1 hx).2

/-- Inserting an element `a` into a finset of elements above `a` makes `a` the minimum. -/
theorem min'_insert_of_forall_le {α : Type*} [LinearOrder α] {a : α}
    {s : Finset α} (hs : ∀ b ∈ s, a ≤ b) : (insert a s).min' (insert_nonempty a s) = a :=
  (min'_eq_iff _ _ a).2 ⟨mem_insert_self a s, by simpa using hs⟩

/-- Removing a lower bound `a` of a finset leaves the elements strictly above `a`. -/
theorem filter_lt_eq_erase_of_forall_le {α : Type*} [PartialOrder α] [DecidableEq α] {s : Finset α}
    {a : α} [DecidablePred (a < ·)] (h : ∀ x ∈ s, a ≤ x) : {x ∈ s | a < x} = s.erase a :=
  (filter_congr fun y hy ↦ ⟨LT.lt.ne', (h y hy).lt_of_ne'⟩).trans (filter_ne' s _)

/-- A nonempty finset of a linear order is an element `a` inserted into a finset of elements
above `a`. -/
theorem Nonempty.exists_forall_lt_insert_eq {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.Nonempty) : ∃ a t, (∀ x ∈ t, a < x) ∧ insert a t = s :=
  ⟨s.min' hs, s.erase (s.min' hs), fun _ ht ↦ min'_lt_of_mem_erase_min' _ _ ht,
    insert_erase (min'_mem s hs)⟩

/-- If `a` lies below every element of `s`, then the elements of `insert a s` that exceed some
element of `insert a s` are those of `s`. -/
theorem filter_exists_lt_insert_of_forall_lt {α : Type*} [Preorder α] [DecidableEq α] {a : α}
    {s : Finset α} [DecidablePred fun x ↦ ∃ y ∈ insert a s, y < x] (h : ∀ x ∈ s, a < x) :
    {x ∈ insert a s | ∃ y ∈ insert a s, y < x} = s := by
  ext x
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, y, rfl | hy, hyx⟩
    · exact absurd hyx (lt_irrefl _)
    · exact absurd hyx (h y hy).not_gt
    · exact hx
    · exact hx
  · exact fun hx ↦ ⟨Or.inr hx, a, Or.inl rfl, h x hx⟩

/-- If a monotone map `f` is not injective on a finset `T` inside `Ioo a b`, or does not map `T`
strictly between `f a` and `f b`, then it identifies two consecutive points `u < v` of
`a < T < b`, at least one of which lies in `T`. -/
theorem exists_adjacent_eq_of_not_card_image_and_image_subset_Ioo {α β : Type*} [LinearOrder α]
    [LocallyFiniteOrder α] [PartialOrder β] [DecidableEq β] [LocallyFiniteOrder β] {f : α → β}
    (hf : Monotone f)
    {a b : α} {T : Finset α} (hT : T ⊆ Ioo a b)
    (h : ¬ (#(T.image f) = #T ∧ T.image f ⊆ Ioo (f a) (f b))) :
    ∃ u v, u < v ∧ (u = a ∨ u ∈ T) ∧ (v = b ∨ v ∈ T) ∧ (u ∈ T ∨ v ∈ T) ∧ f u = f v ∧
      ∀ s ∈ T, ¬ (u < s ∧ s < v) := by
  obtain ⟨u, v', huv', hu, hv', huv'T, hf'⟩ : ∃ u v', u < v' ∧ (u = a ∨ u ∈ T) ∧
      (v' = b ∨ v' ∈ T) ∧ (u ∈ T ∨ v' ∈ T) ∧ f u = f v' := by
    rw [not_and_or] at h
    rcases h with h | h
    · rw [card_image_iff, Set.InjOn] at h
      push Not at h
      obtain ⟨s, hs, s', hs', hfs, hne⟩ := h
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨s, s', hlt, Or.inr hs, Or.inr hs', Or.inl hs, hfs⟩
      · exact ⟨s', s, hlt, Or.inr hs', Or.inr hs, Or.inl hs', hfs.symm⟩
    · obtain ⟨y, hy, hy'⟩ := not_subset.1 h
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
      have hs' := mem_Ioo.1 (hT hs)
      rw [mem_Ioo, not_and_or] at hy'
      rcases hy' with hy' | hy'
      · exact ⟨a, s, hs'.1, Or.inl rfl, Or.inr hs, Or.inr hs, (hf hs'.1.le).eq_of_not_lt hy'⟩
      · exact ⟨s, b, hs'.2, Or.inr hs, Or.inl rfl, Or.inl hs, (hf hs'.2.le).eq_of_not_lt hy'⟩
  -- Replace `v'` by the successor of `u` among `T ∪ {b}`.
  set V := {y ∈ insert b T | u < y}
  have hV : v' ∈ V := mem_filter.2 ⟨by rcases hv' with rfl | hv' <;> simp [*], huv'⟩
  have hvV := V.min'_mem ⟨v', hV⟩
  have hvv' : V.min' ⟨v', hV⟩ ≤ v' := V.min'_le v' hV
  rw [mem_filter, mem_insert] at hvV
  refine ⟨u, V.min' ⟨v', hV⟩, hvV.2, hu, hvV.1, ?_,
    le_antisymm (hf hvV.2.le) ((hf hvv').trans hf'.symm.le), ?_⟩
  · rcases hu with rfl | hu
    · rcases hvV.1 with hvb | hvT
      · exfalso
        rcases huv'T with h | h
        · exact lt_irrefl _ (mem_Ioo.1 (hT h)).1
        · exact not_le.2 (mem_Ioo.1 (hT h)).2 (hvb ▸ hvv')
      · exact Or.inr hvT
    · exact Or.inl hu
  · rintro s hs ⟨hus, hsv⟩
    exact not_le.2 hsv (V.min'_le s (mem_filter.2 ⟨mem_insert_of_mem hs, hus⟩))

/-- For a finset `S` inside `Ioo i j` and a monotone map `g`, the composite `f ∘ g` is injective
on `S` with image strictly between `f (g i)` and `f (g j)` exactly when `g` is injective on `S`
with image strictly between `g i` and `g j`, and `f` is injective on the image of `S` under `g`
with image strictly between `f (g i)` and `f (g j)`. -/
theorem card_image_comp_eq_and_image_comp_subset_Ioo_iff {α β γ : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [Preorder β] [LocallyFiniteOrder β] [Preorder γ]
    [LocallyFiniteOrder γ] [DecidableEq α] [DecidableEq β] (f : α → β) {g : γ → α}
    (hg : Monotone g) {i j : γ} {S : Finset γ} (hS : S ⊆ Ioo i j) :
    (#(S.image (f ∘ g)) = #S ∧ S.image (f ∘ g) ⊆ Ioo (f (g i)) (f (g j))) ↔
      (#(S.image g) = #S ∧ S.image g ⊆ Ioo (g i) (g j)) ∧
        (#((S.image g).image f) = #(S.image g) ∧
          (S.image g).image f ⊆ Ioo (f (g i)) (f (g j))) := by
  rw [← image_image]
  constructor
  · rintro ⟨hc, hsub⟩
    have h₁ := card_image_le (s := S.image g) (f := f)
    have h₂ := card_image_le (s := S) (f := g)
    refine ⟨⟨by omega, fun y hy ↦ ?_⟩, by omega, hsub⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
    have hs' := mem_Ioo.1 (hS hs)
    have hf := mem_Ioo.1 (hsub (mem_image_of_mem f hy))
    refine mem_Ioo.2 ⟨lt_of_le_of_ne (hg hs'.1.le) fun he ↦ ?_,
      lt_of_le_of_ne (hg hs'.2.le) fun he ↦ ?_⟩
    · rw [← he] at hf
      exact lt_irrefl _ hf.1
    · rw [he] at hf
      exact lt_irrefl _ hf.2
  · rintro ⟨⟨hcg, -⟩, hcf, hsub⟩
    exact ⟨hcf.trans hcg, hsub⟩

/-- A strictly monotone map sends elements strictly between `a` and `b` to elements strictly
between their images. -/
theorem _root_.StrictMono.image_subset_Ioo {α β : Type*} [Preorder α] [LocallyFiniteOrder α]
    [Preorder β] [LocallyFiniteOrder β] [DecidableEq β] {e : α → β} (he : StrictMono e)
    {a b : α} {S : Finset α} (hS : S ⊆ Ioo a b) : S.image e ⊆ Ioo (e a) (e b) :=
  image_subset_iff.2 fun _ hs ↦ by simpa using he.mapsTo_Ioo (by simpa using hS hs)

/-- Endpoints `a ≤ b` and a finset `S ⊆ Ioo a b`, all of whose elements are values of a strictly
monotone map `e`, are the images under `e` of endpoints `a' ≤ b'` and of a finset
`S' ⊆ Ioo a' b'`. -/
theorem _root_.StrictMono.exists_image_eq_of_subset_Ioo {α β : Type*} [LinearOrder α]
    [LocallyFiniteOrder α] [Preorder β] [LocallyFiniteOrder β] [DecidableEq β] {e : α → β}
    (he : StrictMono e) {a b : β} {S : Finset β} (hab : a ≤ b) (hS : S ⊆ Ioo a b)
    (ha : ∃ a', e a' = a) (hb : ∃ b', e b' = b) (hSe : ∀ s ∈ S, ∃ s', e s' = s) :
    ∃ a' b' S', e a' = a ∧ e b' = b ∧ S'.image e = S ∧ a' ≤ b' ∧ S' ⊆ Ioo a' b' := by
  classical
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨S', rfl⟩ : ∃ S', S'.image e = S := ⟨S.preimage e he.injective.injOn, by
    rw [image_preimage]
    exact filter_true_of_mem hSe⟩
  refine ⟨a', b', S', rfl, rfl, rfl, he.le_iff_le.1 hab, fun s hs ↦ ?_⟩
  have := mem_Ioo.1 (hS (mem_image_of_mem _ hs))
  exact mem_Ioo.2 ⟨he.lt_iff_lt.1 this.1, he.lt_iff_lt.1 this.2⟩

/-- If `c` is the first element of a finite set `S` after `s`, and every element of `S` strictly
above `c` is strictly above `t₂`, then the elements of `S` after `s` are `c` and the elements after
`t₂`, for any `t₂` with `s ≤ t₂`. -/
theorem filter_lt_eq_insert_of_forall_lt {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] {S : Finset α} {s c t₂ : α}
    (hc : c ∈ S) (hsc : s < c) (hcmin : ∀ t ∈ S, s < t → c ≤ t) (hst : s ≤ t₂)
    (hgap : ∀ t ∈ S, c < t → t₂ < t) :
    {t ∈ S | s < t} = insert c {t ∈ S | t₂ < t} := by
  ext t
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨htS, hst⟩
    rcases (hcmin t htS hst).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨htS, hgap t htS h⟩
  · rintro (rfl | ⟨htS, ht⟩)
    · exact ⟨hc, hsc⟩
    · exact ⟨htS, hst.trans_lt ht⟩

/-- Replacing a point `a` of a finset on which `f` is injective by a point `b` with the same
image keeps `f` injective. -/
theorem injOn_insert_erase {α β : Type*} [DecidableEq α] {f : α → β} {s : Finset α} {a b : α}
    (hs : Set.InjOn f s) (ha : a ∈ s) (hab : f a = f b) :
    Set.InjOn f ↑(insert b (s.erase a)) := by
  have hb : b ∉ (s.erase a : Set α) := fun h ↦
    (mem_erase.1 h).1 (hs (mem_erase.1 h).2 ha hab.symm)
  rw [coe_insert, Set.injOn_insert hb]
  refine ⟨hs.mono (coe_subset.2 (erase_subset a s)), ?_⟩
  rintro ⟨c, hc, hcb⟩
  exact (mem_erase.1 hc).1 (hs (mem_erase.1 hc).2 ha (hcb.trans hab.symm))

/-- Replacing a point `a` of a finset by a point `b` outside it with the same image under `f`
does not change whether `f` is injective on it. -/
theorem injOn_insert_erase_iff {α β : Type*} [DecidableEq α] {f : α → β} {s : Finset α}
    {a b : α} (ha : a ∈ s) (hb : b ∉ s) (hab : f a = f b) :
    Set.InjOn f ↑(insert b (s.erase a)) ↔ Set.InjOn f s := by
  refine ⟨fun h ↦ ?_, fun h ↦ injOn_insert_erase h ha hab⟩
  have h' := injOn_insert_erase h (mem_insert_self b _) hab.symm
  rwa [erase_insert fun h ↦ hb (mem_of_mem_erase h), insert_erase ha] at h'

/-- Removing from `U` the points of the finite set `S` that lie in `U` is removing all of `S`. -/
theorem sdiff_coe_filter_mem_eq {α : Type*} (S : Finset α) (U : Set α) [DecidablePred (· ∈ U)] :
    U \ ↑(S.filter (· ∈ U)) = U \ ↑S := by
  ext z
  simp only [Set.mem_sdiff, coe_filter, Set.mem_ofPred_eq, mem_coe]
  tauto

/-- If the underlying multiset of `s` and `t` together is contained in that of `u` and `v`, and `u`
and `v` both avoid `X`, then `s` and `t` avoid `X` too. -/
theorem disjoint_of_val_add_val_subset {α : Type*} {s t u v X : Finset α}
    (h : s.val + t.val ⊆ u.val + v.val) (hu : Disjoint u X) (hv : Disjoint v X) :
    Disjoint s X ∧ Disjoint t X := by
  have hd : Disjoint (u.val + v.val) X.val := by
    simpa only [Multiset.disjoint_add_left, Finset.disjoint_val] using And.intro hu hv
  simpa only [Multiset.disjoint_add_left, Finset.disjoint_val] using
    Multiset.disjoint_of_subset_left h hd

end Finset

namespace TauCeti

-- The bijection below is Mathlib's, taken from the inline argument in
-- `ContinuousMultilinearMap.changeOrigin_toFormalMultilinearSeries`.
/-- **Summing over the subsets of size one less than `card ι` is summing over the points.** Such a
subset is the complement of a singleton, and `Finset.piecewise` against such a complement is
`Function.update` at the missing point, so a sum of `F` over those subsets is a sum over `ι`.

Use it to turn a formula indexed by the subsets that omit a single point into one indexed by the
omitted point. -/
theorem sum_piecewise_eq_sum_update_of_card_eq_succ {ι : Type*} {α : ι → Type*} {M : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommMonoid M] {m : ℕ} (hm : Fintype.card ι = m + 1)
    (F : ((i : ι) → α i) → M) (f g : (i : ι) → α i) :
    (∑ s : {s : Finset ι // s.card = m}, F (s.val.piecewise f g)) =
      ∑ i : ι, F (Function.update f i (g i)) := by
  refine (Fintype.sum_equiv (e := (Set.powersetCard.ofSingleton.trans
    (Set.powersetCard.compl hm.symm)).trans
      (Equiv.subtypeEquivRight fun _ ↦ Set.powersetCard.mem_iff)) _ _ fun i ↦ ?_).symm
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    Set.powersetCard.coe_compl, Set.powersetCard.coe_ofSingleton, Finset.compl_singleton,
    Finset.piecewise_erase_univ]

end TauCeti

namespace Finset

/-- For an injective ranking `o : ι → α` into a linear order, the closed initial segment
`{l | o l ≤ o k}` is `insert k` on the strict initial segment `{l | o l < o k}`. -/
theorem filter_le_eq_insert_filter_lt {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    {o : ι → α} (ho : Function.Injective o) (k : ι) :
    Finset.univ.filter (fun l ↦ o l ≤ o k) = insert k (Finset.univ.filter fun l ↦ o l < o k) := by
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq, ho.eq_iff, or_comm]

/-- In a finite type with a ranking `o : ι → α` into a linear order, every strict initial segment
`{l | o l < o k}` is either empty or equals a closed initial segment `{l | o l ≤ o m}` for some
`m : ι`. -/
theorem filter_lt_eq_empty_or_exists_filter_le {ι α : Type*} [Fintype ι] [LinearOrder α]
    (o : ι → α) (k : ι) :
    Finset.univ.filter (fun l ↦ o l < o k) = ∅ ∨
      ∃ m : ι, Finset.univ.filter (fun l ↦ o l < o k) =
        Finset.univ.filter (fun l ↦ o l ≤ o m) := by
  rcases (Finset.univ.filter (fun l ↦ o l < o k)).eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ o hne
    refine Or.inr ⟨m, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hl ↦ hmax l (mem_filter.mpr ⟨mem_univ l, hl⟩),
      fun hl ↦ hl.trans_lt (mem_filter.mp hm).2⟩

/-- In a finite type with a ranking `o : ι → α` into a linear order, a property holding on `∅` and
on every closed initial segment `{l | o l ≤ o k}` also holds on every strict initial segment
`{l | o l < o k}`. -/
theorem forall_filter_lt_of_forall_filter_le {ι α : Type*} [Fintype ι] [LinearOrder α]
    (o : ι → α) {P : Finset ι → Prop}
    (hle : ∀ k, P (Finset.univ.filter (fun l ↦ o l ≤ o k))) (h0 : P ∅) (k : ι) :
    P (Finset.univ.filter (fun l ↦ o l < o k)) := by
  rcases filter_lt_eq_empty_or_exists_filter_le o k with h | ⟨m, h⟩
  · exact h ▸ h0
  · exact h ▸ hle m

end Finset
