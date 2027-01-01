/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Density
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.Order

/-!
# Cardinality bounds for finsets

* `List.sum_map_card_le_of_forall_sum_map_ite_le`: a pointwise inequality between the membership
  counts of two lists of finsets bounds their sums of cardinalities.
* `Finset.card_div_fintype_card_mem_Icc`: the normalized cardinality of a finset is in
  the unit interval, by the density bounds in `Mathlib.Data.Finset.Density`.
* `Finset.card_compl_of_card_eq`: in a finite type with `m + n` elements, the complement of an
  `m`-element finset has `n` elements.
* `Equiv.card_image_comp_inl`: the left block of a bijection `e : α ⊕ β ≃ γ` occupies
  `Fintype.card α` elements of `γ`.
* `Finset.card_filter_eq_of_forall_ne`: two maps on a finite type whose fibers over every value
  other than `c` have equal cardinalities also have fibers of equal cardinality over `c`.
* `Finset.card_filter_apply_eq_le`: the graph of a function on a finite type `α` contains at most
  `Fintype.card α` elements of a finset of pairs.
* `Finset.two_le_card_filter_eq_of_no_singleton_fiber_on` and
  `TauCeti.two_le_card_filter_eq_of_no_singleton_fiber`: if every element of a finset (or finite
  type) shares its value under a map with another element, every fiber over the image has at least
  two elements.
* `Finset.card_union_inter_add_card_union_inter_of_partition`: given `T_X ⊆ Y ∪ T_Y ∪ Y'`,
  `T_Y ⊆ X ∪ T_X ∪ X'`, `X ⊥ X'`, and `Y ⊥ Y'`, the cardinalities of the two opposite unions
  `(T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y)` and `(T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)` sum to
  `#T_X + #T_Y`.
* `Finset.card_le_card_sdiff_add_card_inter`: if `s ⊆ t ∪ u` and `s` is disjoint from `r`,
  then `#s ≤ #(t \ r) + #(s ∩ u)`.
* `TauCeti.two_mul_card_image_le_of_no_singleton_fiber`: a map with no singleton fiber has
  at most half as many image elements as domain elements.
* `TauCeti.card_filter_eq_true_eq_card_filter_eq_false` and
  `TauCeti.two_mul_card_filter_eq_true`: a permutation exchanging the two values of a `Bool`-valued
  function, such as a colour-exchanging graph automorphism, matches its two fibres, so the number of
  elements is even.
* `Finset.exists_mem_notMem_ne_of_card_add_one_lt_card`: a finset with at least two more elements
  than `s` has two distinct elements outside `s`.
* `Finset.card_biUnion_eq_sum_card_iff`: the union of a finite family of finsets has as many
  elements as the sum of their cardinalities exactly when the family is pairwise disjoint.
* `Finset.card_sdiff_insert_add_one`: adding an element `a ∈ T \ S` to `S` lowers the number of
  elements of `T` outside `S` by one.
* `Finset.card_insert_erase`: exchanging an element of `s` for one outside `s` keeps `#s`.
* `Finset.card_inter_insert_erase`: exchanging `a ∈ t` for `b ∉ t` changes `#(s ∩ t)` by `+1` if
  `b ∈ s` and by `-1` if `a ∈ s`.
* `Finset.subset_induction`: downward induction on `S ⊆ T`, from `T` itself and steps from
  `S ∪ {a}` to `S`. Mathlib's `Finset.induction_on'` is the upward analogue.
* `Finset.card_sdiff_lt_of_card_eq_min`: if `F ⊆ U` has `min k #U` elements of a nonempty `U`
  and `T ⊆ U` has fewer than `k`, then the number of elements of `T` outside `F` is less than `#F`.
* `Finset.card_lt_card_of_subset_sdiff`: a subset of `s \ u` has strictly smaller cardinality
  than `s` when `u` meets `s`.
* `Finset.card_sdiff_lt_card_sdiff_of_ssubset_left` and
  `Finset.card_sdiff_lt_card_sdiff_of_ssubset_right`: for `S ⊆ U ⊆ T`, raising the bottom or
  lowering the top of the pair `S ⊆ T` strictly to `U` lowers the number of elements of the top
  outside the bottom.
* `Finset.disjoint_and_injOn_of_add_le_card_image_union`: if `#S + #B ≤ #(S.image f ∪ B)`, then
  `S.image f` and `B` are disjoint and `f` is injective on `S`.
* `Finset.card_filter_lt_lt_of_lt`: lowering the threshold of `{i ∈ s | x < f i}` below `f k`
  (`k ∈ s`) strictly increases its cardinality.
* `Finset.card_filter_ne_eq_card_filter_lt_add_card_filter_lt`: the number of elements at which
  `f` differs from `x` is the number above `x` plus the number below `x`.
* `Finset.card_filter_lt_add_card_filter_eq_add_card_filter_lt`: the elements at which `f` lies
  below, at and above `x` partition `s`.
* `Finset.card_filter_lt_le_sum_sub` and `Finset.card_filter_gt_le_sum_sub`: for integer values,
  the number of elements below (above) `x` is at most their total deficit from (excess over) `x`.
* `Finset.eq_sub_one_of_sum_sub_le_card` and `Finset.eq_add_one_of_sum_sub_le_card`: when that
  bound is an equality, every such element has value `x - 1` (respectively `x + 1`).
* `Finset.card_filter_le_eq_card_filter_lt_add_card_filter_eq`: the elements at which `f` is at
  most `x` are those below `x` and those at `x`.
* `Finset.two_mul_card_filter_lt_le_sum_sub_add` and `Finset.two_mul_card_filter_gt_le_sum_sub_add`:
  for integer values, twice the number of elements below (above) `x` is at most their total
  deficit (excess) plus the number of elements at `x - 1` (`x + 1`).
* `Finset.card_filter_eq_sub_one_lt_or_sum_sub_eq` and
  `Finset.card_filter_eq_add_one_lt_or_sum_sub_eq`: either some element below (above) `x` is not
  at `x - 1` (`x + 1`), or the total deficit (excess) of those elements is their number.
* `Finset.card_filter_le_card_filter_of_subset_union`: trading elements of `s` for at least as many
  elements of a set `u` lying below all of `s` leaves at least as many elements in every lower set.
* `Finset.card_filter_mul_right_eq` and `Finset.card_filter_add_right_eq`: right multiplication
  (translation) by an element under which a finset is invariant preserves the number of its
  elements satisfying a predicate.
* `Finset.eq_pair_of_card_eq_two_of_mem`: a two-element finset containing two distinct points is
  the pair of them.
* `Finset.even_card_of_subset_pair`: for `a ≠ b`, a subset of the pair `{a, b}` containing `a`
  exactly when it contains `b` has even size.
* `Finset.even_card_filter_image_erase_eq` and `Finset.odd_card_filter_image_erase_eq_iff`:
  a self-map of a finite type has an odd number of points whose removal leaves exactly the values
  other than `b` exactly when it is injective. This is the door count of Sperner's lemma.
* `Finset.card_filter_ne_and_not_disjoint_le`: if `a ∈ s` and every element of `f a` lies in `f b`
  for at most `t` elements `b ∈ s`, then at most `#(f a) * (t - 1)` elements `b ≠ a` of `s` have
  `f b` meeting `f a`.
* `Finset.exists_inl_notMem_and_inr_notMem_of_card_lt`: a finset with fewer elements than there
  are disjoint pairs of points misses both points of some pair.
* `TauCeti.mem_compl_map_univ_iff` and `TauCeti.card_compl_map_univ`: for an embedding
  `I : α ↪ β` of finite types, the complement of the image of `I` consists of the
  `Fintype.card β - Fintype.card α` elements off the range of `I`.
* `Finset.card_nsmul_le_add_of_le_sub` and `Finset.cast_card_le_div_add_one_of_le_sub`: if a map
  on a finite subset `s` of a linear order increases by at least `A` across strict steps and has
  ordered differences at most `D` (with `-A ≤ D`), then `#s • A ≤ D + A`, and when `A > 0` in a
  strictly ordered division ring, `(#s : K) ≤ D / A + 1`.

## References

* C. Defant, *EnumerativeCombinatorics* (AxiomMath),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
  `Finset.card_filter_apply_eq_le` is adapted from a step of `hitPolynomial_eq_sum_pow_card` in
  `EnumerativeCombinatorics/InclusionExclusion/RookPolynomial.lean`, for any function.
-/

public section

namespace Finset

/-- The cardinality of a finset divided by the size of its ambient finite type lies in
`Set.Icc 0 1`, including when the type is empty. -/
theorem card_div_fintype_card_mem_Icc {α K : Type*} [Fintype α]
    [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] (s : Finset α) :
    (s.card : K) / Fintype.card α ∈ Set.Icc 0 1 := by
  rw [← nnratCast_dens]
  exact ⟨NNRat.cast_nonneg _, NNRat.cast_le_one.mpr s.dens_le_one⟩

/-- In a finite type with `m + n` elements, the complement of an `m`-element finset has `n`
elements. -/
theorem card_compl_of_card_eq {α : Type*} [Fintype α] [DecidableEq α] {m n : ℕ} {s : Finset α}
    (hα : Fintype.card α = m + n) (h : #s = m) : #sᶜ = n := by
  rw [card_compl, hα, h, Nat.add_sub_cancel_left]

/-- The left block of a bijection `e : α ⊕ β ≃ γ` occupies `Fintype.card α` elements of `γ`. -/
theorem _root_.Equiv.card_image_comp_inl {α β γ : Type*} [Fintype α] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) : #(univ.image (e ∘ Sum.inl)) = Fintype.card α := by
  rw [card_image_of_injective _ (e.injective.comp Sum.inl_injective), card_univ]

/-- If two maps on a finite type take every value other than `c` equally often, then they also
take the value `c` equally often. -/
theorem card_filter_eq_of_forall_ne {ι α : Type*} [Fintype ι] [DecidableEq α] {f g : ι → α}
    {c : α} (h : ∀ a ≠ c, #{i | f i = a} = #{i | g i = a}) :
    #{i | f i = c} = #{i | g i = c} := by
  set s := (univ.image f ∪ univ.image g).erase c
  -- The indices where a map is not `c` are counted fiberwise over the values in `s`.
  have hne (u : ι → α) (hu : ∀ i, u i ≠ c → u i ∈ s) :
      #{i | u i ≠ c} = ∑ a ∈ s, #{i | u i = a} := by
    rw [card_eq_sum_card_fiberwise fun i hi ↦ hu i (mem_filter.1 hi).2]
    refine sum_congr rfl fun a ha ↦ congrArg card ?_
    ext i
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hi ↦ hi ▸ ne_of_mem_erase ha
  have hf := hne f fun i hi ↦ mem_erase.2 ⟨hi, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  have hg := hne g fun i hi ↦ mem_erase.2 ⟨hi, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩
  have hsum : ∑ a ∈ s, #{i | f i = a} = ∑ a ∈ s, #{i | g i = a} :=
    sum_congr rfl fun a ha ↦ h a (ne_of_mem_erase ha)
  have hf' := card_filter_add_card_filter_not (s := univ) (fun i ↦ f i = c)
  have hg' := card_filter_add_card_filter_not (s := univ) (fun i ↦ g i = c)
  simp only [ne_eq] at hf hg
  omega

/-- The graph of a function `f : α → β` contains at most `Fintype.card α` elements of a finset of
pairs. -/
theorem card_filter_apply_eq_le {α β : Type*} [Fintype α] [DecidableEq β] (s : Finset (α × β))
    (f : α → β) : #{c ∈ s | f c.1 = c.2} ≤ Fintype.card α :=
  card_le_card_of_injOn (t := univ) Prod.fst (by simp) <|
    (Set.fst_injOn_graph (s := Set.univ) (f := f)).mono fun c hc ↦ by simp_all

/-- If every element of `s` shares its value under `f` with another element of `s`, then
every fiber of `f` on `s` over `s.image f` has at least two elements. -/
theorem two_le_card_filter_eq_of_no_singleton_fiber_on {ι β : Type*} [DecidableEq β]
    {f : ι → β} (s : Finset ι) (h : ∀ a ∈ s, ∃ b ≠ a, b ∈ s ∧ f b = f a) :
    ∀ y ∈ s.image f, 2 ≤ #{a ∈ s | f a = y} := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
  obtain ⟨b, hba, hb, hfb⟩ := h a ha
  exact one_lt_card.2 ⟨a, mem_filter.2 ⟨ha, rfl⟩, b, mem_filter.2 ⟨hb, hfb⟩, hba.symm⟩

/-- Lowering the threshold of `{i ∈ s | x < f i}` below `f k` (for `k ∈ s`) strictly increases
its cardinality. -/
theorem card_filter_lt_lt_of_lt {α β : Type*} [Preorder β] {s : Finset α} {f : α → β} {x : β}
    {k : α} [DecidablePred fun i ↦ f k < f i] [DecidablePred fun i ↦ x < f i]
    (hk : k ∈ s) (h : x < f k) :
    #{i ∈ s | f k < f i} < #{i ∈ s | x < f i} :=
  card_lt_card <| ssubset_iff_of_subset
    (fun _ hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1, h.trans (mem_filter.mp hi).2⟩)
    |>.mpr ⟨k, mem_filter.mpr ⟨hk, h⟩, by simp⟩

/-- The number of elements of `s` at which `f` differs from `x` is the number at which it lies
above `x` plus the number at which it lies below `x`. -/
theorem card_filter_ne_eq_card_filter_lt_add_card_filter_lt {α β : Type*} [LinearOrder β]
    (s : Finset α) (f : α → β) (x : β) :
    #{i ∈ s | f i ≠ x} = #{i ∈ s | x < f i} + #{i ∈ s | f i < x} := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ h ↦ (lt_asymm h).elim), ← filter_or]
  exact congrArg card (filter_congr fun _ _ ↦ ne_iff_gt_or_lt)

/-- The elements of `s` at which `f` lies below, at and above `x` partition `s`. -/
theorem card_filter_lt_add_card_filter_eq_add_card_filter_lt {α β : Type*} [LinearOrder β]
    (s : Finset α) (f : α → β) (x : β) :
    #{i ∈ s | f i < x} + #{i ∈ s | f i = x} + #{i ∈ s | x < f i} = #s := by
  have hne := card_filter_ne_eq_card_filter_lt_add_card_filter_lt s f x
  have hsplit := card_filter_add_card_filter_not (s := s) fun i ↦ f i = x
  simp only [← ne_eq] at hsplit
  omega

/-- The number of elements of `s` at which the integer-valued `f` lies below `x` is at most their
total deficit from `x`. -/
theorem card_filter_lt_le_sum_sub {α : Type*} (s : Finset α) (f : α → ℤ) (x : ℤ) :
    (#{i ∈ s | f i < x} : ℤ) ≤ ∑ i ∈ s with f i < x, (x - f i) := by
  simpa using card_nsmul_le_sum _ (fun i ↦ x - f i) 1 fun i hi ↦ by
    simp only [mem_filter] at hi
    omega

/-- The number of elements of `s` at which the integer-valued `f` lies above `x` is at most their
total excess over `x`. -/
theorem card_filter_gt_le_sum_sub {α : Type*} (s : Finset α) (f : α → ℤ) (x : ℤ) :
    (#{i ∈ s | x < f i} : ℤ) ≤ ∑ i ∈ s with x < f i, (f i - x) := by
  simpa only [neg_lt_neg_iff, sub_neg_eq_add, neg_add_eq_sub] using
    card_filter_lt_le_sum_sub s (fun i ↦ -f i) (-x)

/-- If the total deficit from `x` of the elements of `s` at which the integer-valued `f` lies
below `x` is at most their number, `f` takes the value `x - 1` at each of them. -/
theorem eq_sub_one_of_sum_sub_le_card {α : Type*} {s : Finset α} {f : α → ℤ} {x : ℤ}
    (h : ∑ i ∈ s with f i < x, (x - f i) ≤ #{i ∈ s | f i < x}) {i : α} (hi : i ∈ s)
    (hlt : f i < x) : f i = x - 1 := by
  -- Every element below `x` contributes at least one to the deficit, so each contributes
  -- exactly one.
  have hle : ∀ j ∈ s.filter (f · < x), (1 : ℤ) ≤ x - f j := fun j hj ↦ by
    simp only [mem_filter] at hj
    omega
  have hsum : ∑ j ∈ s with f j < x, (1 : ℤ) = ∑ j ∈ s with f j < x, (x - f j) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact le_antisymm (card_filter_lt_le_sum_sub s f x) h
  have := (sum_eq_sum_iff_of_le hle).1 hsum i (mem_filter.2 ⟨hi, hlt⟩)
  omega

/-- If the total excess over `x` of the elements of `s` at which the integer-valued `f` lies
above `x` is at most their number, `f` takes the value `x + 1` at each of them. -/
theorem eq_add_one_of_sum_sub_le_card {α : Type*} {s : Finset α} {f : α → ℤ} {x : ℤ}
    (h : ∑ i ∈ s with x < f i, (f i - x) ≤ #{i ∈ s | x < f i}) {i : α} (hi : i ∈ s)
    (hlt : x < f i) : f i = x + 1 := by
  have := eq_sub_one_of_sum_sub_le_card (f := fun i ↦ -f i) (x := -x)
    (by simpa only [neg_lt_neg_iff, sub_neg_eq_add, neg_add_eq_sub] using h) hi
    (neg_lt_neg hlt)
  omega

/-- The elements of `s` at which `f` is at most `x` are those at which it lies below `x` together
with those at which it equals `x`. -/
theorem card_filter_le_eq_card_filter_lt_add_card_filter_eq {α β : Type*} [LinearOrder β]
    (s : Finset α) (f : α → β) (x : β) :
    #{i ∈ s | f i ≤ x} = #{i ∈ s | f i < x} + #{i ∈ s | f i = x} := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ h h' ↦ h.ne h'), ← filter_or]
  exact congrArg card (filter_congr fun _ _ ↦ le_iff_lt_or_eq)

/-- For integer values, twice the number of elements of `s` below `x` is at most their total
deficit from `x` plus the number of elements at `x - 1`: every element below `x - 1` has deficit
at least two. -/
theorem two_mul_card_filter_lt_le_sum_sub_add {α : Type*} (s : Finset α) (f : α → ℤ) (x : ℤ) :
    2 * (#{i ∈ s | f i < x} : ℤ) ≤
      ∑ i ∈ s with f i < x, (x - f i) + #{i ∈ s | f i = x - 1} := by
  have hcount : ∑ i ∈ s with f i < x, (if f i = x - 1 then (1 : ℤ) else 0) =
      #{i ∈ s | f i = x - 1} := by
    rw [sum_boole, filter_filter,
      filter_congr fun i _ ↦ show f i < x ∧ f i = x - 1 ↔ f i = x - 1 by omega]
  have := card_nsmul_le_sum {i ∈ s | f i < x}
    (fun i ↦ x - f i + if f i = x - 1 then 1 else 0) 2 fun i hi ↦ by
      simp only [mem_filter] at hi
      split_ifs <;> omega
  rw [sum_add_distrib, hcount, nsmul_eq_mul] at this
  omega

/-- For integer values, twice the number of elements of `s` above `x` is at most their total
excess over `x` plus the number of elements at `x + 1`. -/
theorem two_mul_card_filter_gt_le_sum_sub_add {α : Type*} (s : Finset α) (f : α → ℤ) (x : ℤ) :
    2 * (#{i ∈ s | x < f i} : ℤ) ≤
      ∑ i ∈ s with x < f i, (f i - x) + #{i ∈ s | f i = x + 1} := by
  simpa only [neg_lt_neg_iff, sub_neg_eq_add, neg_add_eq_sub, ← neg_add', neg_inj] using
    two_mul_card_filter_lt_le_sum_sub_add s (fun i ↦ -f i) (-x)

/-- For integer values, either some element of `s` below `x` does not have value `x - 1`, or the
total deficit from `x` of the elements below `x` is their number. -/
theorem card_filter_eq_sub_one_lt_or_sum_sub_eq {α : Type*} (s : Finset α) (f : α → ℤ)
    (x : ℤ) :
    #{i ∈ s | f i = x - 1} < #{i ∈ s | f i < x} ∨
      ∑ i ∈ s with f i < x, (x - f i) = #{i ∈ s | f i < x} := by
  have hsub : {i ∈ s | f i = x - 1} ⊆ {i ∈ s | f i < x} := fun i hi ↦ by
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, by omega⟩
  refine (card_le_card hsub).lt_or_eq.imp_right fun heq ↦ ?_
  rw [← eq_of_subset_of_card_le hsub heq.ge,
    sum_congr rfl fun i (hi : i ∈ {i ∈ s | f i = x - 1}) ↦ show x - f i = 1 by
      simp only [mem_filter] at hi
      omega]
  simp

/-- For integer values, either some element of `s` above `x` does not have value `x + 1`, or the
total excess over `x` of the elements above `x` is their number. -/
theorem card_filter_eq_add_one_lt_or_sum_sub_eq {α : Type*} (s : Finset α) (f : α → ℤ)
    (x : ℤ) :
    #{i ∈ s | f i = x + 1} < #{i ∈ s | x < f i} ∨
      ∑ i ∈ s with x < f i, (f i - x) = #{i ∈ s | x < f i} := by
  simpa only [neg_lt_neg_iff, sub_neg_eq_add, neg_add_eq_sub, ← neg_add', neg_inj] using
    card_filter_eq_sub_one_lt_or_sum_sub_eq s (fun i ↦ -f i) (-x)

/-- A finset with at least two more elements than `s` has two distinct elements outside `s`.
Mathlib's `Finset.exists_mem_notMem_of_card_lt_card` gives one such element when `#s < #t`. -/
theorem exists_mem_notMem_ne_of_card_add_one_lt_card {α : Type*} {s t : Finset α}
    (h : #s + 1 < #t) : ∃ a ∈ t, ∃ b ∈ t, a ∉ s ∧ b ∉ s ∧ a ≠ b := by
  classical
  have hcard : 1 < #(t \ s) := by
    have := le_card_sdiff s t
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hcard
  exact ⟨a, (mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, (mem_sdiff.mp ha).2,
    (mem_sdiff.mp hb).2, hab⟩

/-- The union of a finite family of finsets has as many elements as the sum of their
cardinalities exactly when the family is pairwise disjoint. Mathlib's `Finset.card_biUnion` is
the reverse implication. -/
theorem card_biUnion_eq_sum_card_iff {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} :
    #(s.biUnion t) = ∑ i ∈ s, #(t i) ↔ (s : Set ι).PairwiseDisjoint t := by
  classical
  refine ⟨fun h i hi j hj hij ↦ ?_, card_biUnion⟩
  rw [mem_coe] at hi hj
  rw [Function.onFun, disjoint_left]
  intro a hai haj
  -- A common element `a` of `t i` and `t j` is counted twice in the sum.
  have hunion : s.biUnion t = (s.erase j).biUnion t ∪ t j := by
    conv_lhs => rw [← insert_erase hj]
    rw [biUnion_insert, union_comm]
  have hle : #((s.erase j).biUnion t) ≤ ∑ i ∈ s.erase j, #(t i) := card_biUnion_le
  have hinter : 1 ≤ #((s.erase j).biUnion t ∩ t j) :=
    one_le_card.2 ⟨a, mem_inter.2 ⟨mem_biUnion.2 ⟨i, mem_erase.2 ⟨hij, hi⟩, hai⟩, haj⟩⟩
  have hcu := card_union_add_card_inter ((s.erase j).biUnion t) (t j)
  rw [← hunion, h, ← add_sum_erase s _ hj] at hcu
  omega

variable {ι : Type*} [DecidableEq ι]

/-- Adding an element `a ∈ T \ S` to `S` lowers the number of elements of `T` outside `S` by
one. -/
theorem card_sdiff_insert_add_one {S T : Finset ι} {a : ι} (ha : a ∈ T \ S) :
    #(T \ insert a S) + 1 = #(T \ S) := by
  rw [sdiff_insert, card_erase_add_one ha]

/-- Exchanging an element `a ∈ s` for an element `b ∉ s` keeps the number of elements. -/
theorem card_insert_erase {s : Finset ι} {a b : ι} (ha : a ∈ s) (hb : b ∉ s) :
    #(insert b (s.erase a)) = #s := by
  rw [card_insert_of_notMem fun h ↦ hb (mem_of_mem_erase h), card_erase_add_one ha]

/-- Exchanging a member for a nonmember preserves the filtered count if both satisfy
`p` or neither does. -/
theorem card_filter_insert_erase (s : Finset ι) {a b : ι} (p : ι → Prop) [DecidablePred p]
    (ha : a ∈ s) (hb : b ∉ s) (h : p a ↔ p b) :
    #((insert b (s.erase a)).filter p) = #(s.filter p) := by
  rw [filter_insert, filter_erase]
  by_cases hp : p b
  · rw [ite_eq_left hp]
    exact card_insert_erase (mem_filter.mpr ⟨ha, h.mpr hp⟩) fun hx ↦ hb (mem_filter.mp hx).1
  · rw [ite_eq_right hp, erase_eq_of_notMem fun hx ↦ hp (h.mp (mem_filter.mp hx).2)]

/-- Exchanging an element `a ∈ t` for an element `b ∉ t` changes the size of the intersection with
a set `s` by `+1` if `b ∈ s` and by `-1` if `a ∈ s`. -/
theorem card_inter_insert_erase (s : Finset ι) {t : Finset ι} {a b : ι} (ha : a ∈ t)
    (hb : b ∉ t) :
    #(s ∩ insert b (t.erase a)) + (if a ∈ s then 1 else 0) =
      #(s ∩ t) + if b ∈ s then 1 else 0 := by
  have hb' : b ∉ s ∩ t.erase a := fun h ↦ hb (mem_of_mem_erase (mem_inter.1 h).2)
  have h₁ : #(s ∩ insert b (t.erase a)) = #(s ∩ t.erase a) + if b ∈ s then 1 else 0 := by
    split_ifs with hbs
    · rw [inter_insert_of_mem hbs, card_insert_of_notMem hb']
    · rw [inter_insert_of_notMem hbs, add_zero]
  have h₂ : #(s ∩ t.erase a) + (if a ∈ s then 1 else 0) = #(s ∩ t) := by
    rw [inter_erase]
    split_ifs with has
    · exact card_erase_add_one (mem_inter.2 ⟨has, ha⟩)
    · rw [erase_eq_of_notMem fun h ↦ has (mem_inter.1 h).1, add_zero]
  omega

/-- Downward induction on `S ⊆ T`: a property holding at `T`, and passing from `S ∪ {a}` to `S`,
holds for every `S ⊆ T`. -/
theorem subset_induction {T : Finset ι} {P : ∀ S, S ⊆ T → Prop}
    (self : P T Subset.rfl)
    (step : ∀ S a, a ∉ S → ∀ h : insert a S ⊆ T,
      P (insert a S) h → P S ((S.subset_insert a).trans h)) (S : Finset ι) (h : S ⊆ T) :
    P S h := by
  induction hk : #(T \ S) generalizing S with
  | zero =>
    obtain rfl := Subset.antisymm h (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk))
    exact self
  | succ k ih =>
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #(T \ S))
    have h' : insert a S ⊆ T := insert_subset (mem_sdiff.1 ha).1 h
    exact step S a (mem_sdiff.1 ha).2 h'
      (ih _ h' (by have := card_sdiff_insert_add_one ha; omega))

/-- If `F` has `min k #U` of the elements of a nonempty set `U`, and `T ⊆ U` has fewer than `k`
elements, then the number of elements of `T` outside `F` is less than the number `#F` of all
elements of `F`. -/
theorem card_sdiff_lt_of_card_eq_min {F T U : Finset ι} {k : ℕ}
    (hFU : F ⊆ U) (hTU : T ⊆ U) (hU : U.Nonempty) (hF : #F = min k #U) (hT : #T < k) :
    #(T \ F) < #F := by
  by_cases hkU : k ≤ #U
  · exact (card_le_card sdiff_subset).trans_lt (by omega)
  · rw [eq_of_subset_of_card_le hFU (by omega), sdiff_eq_empty_iff_subset.2 hTU, card_empty]
    exact hU.card_pos

/-- A subset of `s \ u` has strictly smaller cardinality than `s` whenever `u` meets `s`. -/
theorem card_lt_card_of_subset_sdiff {t s u : Finset ι}
    (hsub : t ⊆ s \ u) {v : ι} (hvs : v ∈ s) (hvu : v ∈ u) : #t < #s :=
  card_lt_card (ssubset_iff_exists_subset_erase.2
    ⟨v, hvs, subset_erase.2 ⟨hsub.trans sdiff_subset, fun hv => (mem_sdiff.1 (hsub hv)).2 hvu⟩⟩)

/-- Raising the bottom of a pair `S ⊂ U ⊆ T` shortens it: `#(T \ U) < #(T \ S)`. -/
theorem card_sdiff_lt_card_sdiff_of_ssubset_left {S U T : Finset ι} (hSU : S ⊂ U)
    (hUT : U ⊆ T) : #(T \ U) < #(T \ S) := by
  have := card_lt_card hSU
  have := card_le_card hUT
  rw [card_sdiff_of_subset hUT, card_sdiff_of_subset (hSU.subset.trans hUT)]
  omega

/-- Lowering the top of a pair `S ⊆ U ⊂ T` shortens it: `#(U \ S) < #(T \ S)`. -/
theorem card_sdiff_lt_card_sdiff_of_ssubset_right {S U T : Finset ι} (hSU : S ⊆ U)
    (hUT : U ⊂ T) : #(U \ S) < #(T \ S) :=
  card_lt_card (sdiff_lt_sdiff_right hUT hSU)

/-- If `#S + #B ≤ #(S.image f ∪ B)`, then `S.image f` and `B` are disjoint and `f` is injective
on `S`. -/
theorem disjoint_and_injOn_of_add_le_card_image_union {α β : Type*} [DecidableEq β]
    {S : Finset α} {B : Finset β} {f : α → β} (h : #S + #B ≤ #(S.image f ∪ B)) :
    Disjoint (S.image f) B ∧ Set.InjOn f S := by
  have hunion := card_union_add_card_inter (S.image f) B
  have hle : #(S.image f) ≤ #S := card_image_le
  refine ⟨disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (by omega)),
    card_image_iff.1 (by omega)⟩

/-- Trading elements for smaller ones keeps them in a lower set: if `t ⊆ s ∪ u` has at least as
many elements as `s`, and every element of `u` lies below every element of `s`, then for every
predicate `p` closed under passing to smaller elements, such as `· < m`, at least as many elements
of `t` as of `s` satisfy `p`. -/
theorem card_filter_le_card_filter_of_subset_union {α : Type*} [Preorder α] [DecidableEq α]
    {s t u : Finset α} (hts : t ⊆ s ∪ u) (hcard : #s ≤ #t) (hle : ∀ a ∈ s, ∀ b ∈ u, b ≤ a)
    (p : α → Prop) [DecidablePred p] (hp : ∀ ⦃x y⦄, x ≤ y → p y → p x) :
    #{x ∈ s | p x} ≤ #{x ∈ t | p x} := by
  by_cases h : ∀ a ∈ s \ t, ¬ p a
  · -- Every element of `s` satisfying `p` already lies in `t`.
    refine card_le_card fun x hx => ?_
    obtain ⟨hxs, hxp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨by_contra fun hxt => h x (mem_sdiff.mpr ⟨hxs, hxt⟩) hxp, hxp⟩
  · -- Some element of `s \ t` satisfies `p`, hence so does all of `u ⊇ t \ s`.
    push Not at h
    obtain ⟨a, ha, hap⟩ := h
    have htu : t \ s ⊆ u := fun x hx => by
      obtain ⟨hxt, hxs⟩ := mem_sdiff.mp hx
      simpa [hxs] using hts hxt
    have hs : #{x ∈ s | p x} ≤ #{x ∈ s ∩ t | p x} + #(s \ t) :=
      (card_le_card fun x hx => by
        obtain ⟨hxs, hxp⟩ := mem_filter.mp hx
        by_cases hxt : x ∈ t <;> simp [hxs, hxt, hxp]).trans (card_union_le _ _)
    have hge : #{x ∈ s ∩ t | p x} + #(t \ s) ≤ #{x ∈ t | p x} := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun x hx hx' =>
        (mem_sdiff.mp hx').2 (mem_inter.mp (mem_filter.mp hx).1).1)]
      refine card_le_card fun x hx => ?_
      rcases mem_union.mp hx with hx | hx
      · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
          hp (hle a (mem_sdiff.mp ha).1 x (htu hx)) hap⟩
    have := card_sdiff_le_card_sdiff_iff.mpr hcard
    omega

/-- Right multiplication by `g`, under which membership in `B` is invariant, does not change the
number of elements of `B` satisfying a predicate. -/
@[to_additive /-- Translation by `g`, under which membership in `B` is invariant, does not change
the number of elements of `B` satisfying a predicate. -/]
theorem card_filter_mul_right_eq {G : Type*} [Group G] {B : Finset G} {g : G}
    (hB : ∀ x, x * g ∈ B ↔ x ∈ B) (p : G → Prop) [DecidablePred p] :
    #{x ∈ B | p (x * g)} = #{x ∈ B | p x} := by
  refine card_nbij' (· * g) (· * g⁻¹) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x _ ↦ by simp)
    (fun y _ ↦ by simp)
  · rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨(hB x).mpr hx.1, hx.2⟩
  · rw [mem_coe, mem_filter] at hy ⊢
    rw [inv_mul_cancel_right]
    exact ⟨(hB _).mp (by rw [inv_mul_cancel_right]; exact hy.1), hy.2⟩

/-- A two-element finset containing two distinct points is the pair of them. -/
theorem eq_pair_of_card_eq_two_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}
    (hs : #s = 2) (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : s = {x, y} :=
  (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [hs, card_pair hxy])).symm

/-- A subset of a pair `{a, b}` of distinct elements that contains `a` exactly when it contains `b`
has even size: it is empty or the whole pair. -/
theorem even_card_of_subset_pair {α : Type*} [DecidableEq α] {a b : α} {D : Finset α}
    (hab : a ≠ b) (hD : D ⊆ {a, b}) (h : a ∈ D ↔ b ∈ D) : Even #D := by
  by_cases ha : a ∈ D
  · rw [Subset.antisymm hD (insert_subset ha (singleton_subset_iff.2 (h.1 ha))), card_pair hab]
    exact even_two
  · rw [eq_empty_of_forall_notMem (s := D) fun x hx => by
      rcases mem_insert.1 (hD hx) with rfl | hx'
      · exact ha hx
      · exact ha (h.2 (mem_singleton.1 hx' ▸ hx))]
    simp

/-- A self-map of a finite type that is not injective has an even number of points whose removal
leaves exactly the values other than `b`: none, or the two points of its only collision. -/
theorem even_card_filter_image_erase_eq {α : Type*} [Fintype α] [DecidableEq α] {f : α → α}
    {b : α} (hinj : ¬Function.Injective f) :
    Even #{t | (univ.erase t).image f = univ.erase b} := by
  obtain ⟨x, y, hfxy, hxy⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
    simpa [Function.Injective] using hinj
  -- removing a point of a colliding pair does not change the image
  have himg (x y : α) (hxy : x ≠ y) (hf : f x = f y) :
      (univ.erase x).image f = univ.image f := by
    refine (image_subset_image (erase_subset _ _)).antisymm fun z hz => ?_
    obtain ⟨w, -, rfl⟩ := mem_image.1 hz
    by_cases hw : w = x
    · subst hw
      exact mem_image.2 ⟨y, mem_erase.2 ⟨hxy.symm, mem_univ _⟩, hf.symm⟩
    · exact mem_image_of_mem f (mem_erase.2 ⟨hw, mem_univ _⟩)
  set D : Finset α := {t | (univ.erase t).image f = univ.erase b}
  -- removing any other point leaves a collision, so too few values
  have hD : D ⊆ {x, y} := fun t ht => by
    simp only [D, mem_filter, mem_univ, true_and] at ht
    by_contra htxy
    simp only [mem_insert, mem_singleton, not_or] at htxy
    have hcard := congrArg card ht
    rw [card_erase_of_mem (mem_univ _), ← card_erase_of_mem (mem_univ t)] at hcard
    exact hxy (card_image_iff.1 hcard (by simp [Ne.symm htxy.1]) (by simp [Ne.symm htxy.2]) hfxy)
  have hxyD : x ∈ D ↔ y ∈ D := by
    simp only [D, mem_filter, mem_univ, true_and, himg x y hxy hfxy, himg y x hxy.symm hfxy.symm]
  exact even_card_of_subset_pair hxy hD hxyD

/-- A self-map of a finite type has an odd number of points whose removal leaves exactly the values
other than `b` exactly when it is injective; it then has one, the point mapped to `b`. -/
theorem odd_card_filter_image_erase_eq_iff {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (b : α) : Odd #{t | (univ.erase t).image f = univ.erase b} ↔ Function.Injective f := by
  refine ⟨fun hodd => by_contra fun hinj =>
    Nat.not_odd_iff_even.2 (even_card_filter_image_erase_eq hinj) hodd, fun hinj => ?_⟩
  have hsurj := Finite.injective_iff_surjective.1 hinj
  obtain ⟨a, ha⟩ := hsurj b
  rw [card_eq_one.2 ⟨a, ?_⟩]
  · exact odd_one
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton, image_erase hinj,
    image_univ_of_surjective hsurj, erase_inj _ (mem_univ _)]
  exact ⟨fun h => hinj (h.trans ha.symm), fun h => h ▸ ha⟩

/-- If every element of `f a` lies in `f b` for at most `t` elements `b` of `s`, and `a ∈ s`, then
at most `#(f a) * (t - 1)` elements `b ≠ a` of `s` have `f b` meeting `f a`. -/
theorem card_filter_ne_and_not_disjoint_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {f : α → Finset β} {a : α} {t : ℕ} (ha : a ∈ s)
    (ht : ∀ v ∈ f a, #{b ∈ s | v ∈ f b} ≤ t) :
    #{b ∈ s | b ≠ a ∧ ¬Disjoint (f a) (f b)} ≤ #(f a) * (t - 1) :=
  calc #{b ∈ s | b ≠ a ∧ ¬Disjoint (f a) (f b)}
      _ ≤ #((f a).biUnion fun v ↦ {b ∈ s | v ∈ f b}.erase a) := by
        refine card_le_card fun b hb ↦ ?_
        obtain ⟨hbs, hba, hab⟩ := mem_filter.1 hb
        obtain ⟨v, hva, hvb⟩ := not_disjoint_iff.1 hab
        exact mem_biUnion.2 ⟨v, hva, mem_erase.2 ⟨hba, mem_filter.2 ⟨hbs, hvb⟩⟩⟩
      _ ≤ #(f a) * (t - 1) := card_biUnion_le_card_mul _ _ _ fun v hv ↦ by
        rw [card_erase_of_mem (mem_filter.2 ⟨ha, hv⟩)]
        exact Nat.sub_le_sub_right (ht v hv) 1

/-- A finset with fewer elements than there are disjoint pairs `{p (.inl r), p (.inr r)}` of points
misses both points of some pair. -/
theorem exists_inl_notMem_and_inr_notMem_of_card_lt {α ι : Type*} [Fintype ι]
    (p : ι ⊕ ι ↪ α) {s : Finset α} (hs : #s < Fintype.card ι) :
    ∃ r, p (.inl r) ∉ s ∧ p (.inr r) ∉ s := by
  classical
  by_contra! h
  have : #(univ : Finset ι) ≤ #s := by
    refine card_le_card_of_injOn
      (fun r => if p (.inl r) ∈ s then p (.inl r) else p (.inr r)) ?_ ?_
    · intro r _
      dsimp only
      split_ifs with h'
      exacts [h', h r h']
    · intro r _ r' _ hrr'
      dsimp only at hrr'
      split_ifs at hrr' <;> simpa using p.injective hrr'
  rw [card_univ] at this
  omega

end Finset

namespace List

open Finset

/-- A pointwise inequality between the membership counts of two lists of finsets yields the
corresponding inequality between their sums of cardinalities. -/
theorem sum_map_card_le_of_forall_sum_map_ite_le {V : Type*} [DecidableEq V]
    (l₁ l₂ : List (Finset V))
    (h : ∀ v, (l₁.map fun s ↦ if v ∈ s then 1 else 0).sum ≤
      (l₂.map fun s ↦ if v ∈ s then 1 else 0).sum) :
    (l₁.map card).sum ≤ (l₂.map card).sum := by
  let U : Finset V := l₁.foldr (· ∪ ·) ∅ ∪ l₂.foldr (· ∪ ·) ∅
  have hcard (l : List (Finset V)) (hl : ∀ s ∈ l, s ⊆ U) :
      (l.map card).sum = ∑ v ∈ U, (l.map fun s ↦ if v ∈ s then 1 else 0).sum := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht),
        ← sum_add_distrib, Finset.card_eq_sum_ite (hl s List.mem_cons_self)]
  have hsub (l : List (Finset V)) : ∀ s ∈ l, s ⊆ l.foldr (· ∪ ·) ∅ := by
    induction l with
    | nil => simp
    | cons t l ih =>
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact subset_union_left
      · exact (ih s hs).trans subset_union_right
  rw [hcard l₁ fun s hs ↦ (hsub l₁ s hs).trans subset_union_left,
    hcard l₂ fun s hs ↦ (hsub l₂ s hs).trans subset_union_right]
  exact Finset.sum_le_sum fun v _ ↦ h v

end List

namespace TauCeti

open Finset

section BoolFibres

variable {V : Type*} [Fintype V]

/-- **A permutation exchanging the two values of a `Bool`-valued function matches its two fibres**:
if `c (f v) = !c v` for every `v`, then `c` takes the values `true` and `false` equally often. For
a two-colouring of a graph, this says that a colour-exchanging permutation matches the two colour
classes. -/
theorem card_filter_eq_true_eq_card_filter_eq_false (c : V → Bool) (f : V ≃ V)
    (h : ∀ v, c (f v) = !c v) : #{v | c v = true} = #{v | c v = false} :=
  Finset.card_equiv f fun v ↦ by simp [h]

/-- **A finite type with a permutation exchanging the two values of a `Bool`-valued function has
even cardinality**: each fibre holds half of the elements. In particular, a finite graph with a
colour-exchanging automorphism has an even number of vertices. -/
theorem two_mul_card_filter_eq_true (c : V → Bool) (f : V ≃ V) (h : ∀ v, c (f v) = !c v) :
    2 * #{v | c v = true} = Fintype.card V := by
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun v ↦ c v = true
  rw [Finset.card_univ] at htot
  rw [Nat.two_mul, ← htot]
  congr 1
  convert card_filter_eq_true_eq_card_filter_eq_false c f h using 3
  simp

end BoolFibres

section ComplMapUniv

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- The elements off the image of `I` are the complement of the image of `I`. -/
theorem mem_compl_map_univ_iff {I : α ↪ β} {m : β} :
    m ∈ (univ.map I)ᶜ ↔ m ∉ Set.range I := by
  simp

/-- There are `Fintype.card β - Fintype.card α` elements off the image of `I`. -/
theorem card_compl_map_univ (I : α ↪ β) :
    #(univ.map I)ᶜ = Fintype.card β - Fintype.card α := by
  rw [card_compl, card_map, card_univ]

end ComplMapUniv

variable {ι β : Type*} [Fintype ι] [DecidableEq β] {f : ι → β}

/-- If every element of a finite type shares its value under `f` with another element, then
every fiber of `f` over its image has at least two elements. -/
theorem two_le_card_filter_eq_of_no_singleton_fiber (h : ∀ a, ∃ b ≠ a, f b = f a) :
    ∀ y ∈ univ.image f, 2 ≤ #{a | f a = y} :=
  univ.two_le_card_filter_eq_of_no_singleton_fiber_on fun a _ ↦
    let ⟨b, hba, hb⟩ := h a; ⟨b, hba, mem_univ b, hb⟩

/-- A map whose fibers contain at least two elements has at most half as many image elements
as domain elements. -/
theorem two_mul_card_image_le_of_no_singleton_fiber (h : ∀ a, ∃ b ≠ a, f b = f a) :
    2 * #(univ.image f) ≤ Fintype.card ι := by
  simpa only [card_univ] using
    mul_card_image_le_card univ 2 (two_le_card_filter_eq_of_no_singleton_fiber h)

end TauCeti

namespace Finset

/-- Given `T_X ⊆ Y ∪ T_Y ∪ Y'`, `T_Y ⊆ X ∪ T_X ∪ X'`, `X ⊥ X'`, and `Y ⊥ Y'`, the
cardinalities of the two opposite unions `(T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y)` and
`(T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)` sum to `#T_X + #T_Y` (counting each element of `T_X`
once and each element of `T_Y` once, hence `T_X ∩ T_Y` twice). -/
theorem card_union_inter_add_card_union_inter_of_partition {α : Type*} [DecidableEq α]
    {X T_X X' Y T_Y Y' : Finset α}
    (hTX : T_X ⊆ Y ∪ T_Y ∪ Y') (hTY : T_Y ⊆ X ∪ T_X ∪ X')
    (hX : Disjoint X X') (hY : Disjoint Y Y') :
    #((T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y)) + #((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) =
      #T_X + #T_Y := by
  have hunion :
      ((T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y)) ∪ ((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) =
        T_X ∪ T_Y := by
    ext a
    simp only [mem_union, mem_inter]
    constructor
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ((⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h⟩))
      · exact .inl h
      · exact .inl h
      · exact .inr h
      · exact .inl h
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · have h' := hTX h
        simp only [mem_union] at h'
        rcases h' with (hy | hty) | hy'
        · exact .inl (.inl (.inl ⟨h, hy⟩))
        · exact .inl (.inl (.inr ⟨h, hty⟩))
        · exact .inr (.inl (.inl ⟨h, hy'⟩))
      · have h' := hTY h
        simp only [mem_union] at h'
        rcases h' with (hx | htx) | hx'
        · exact .inl (.inr ⟨hx, h⟩)
        · exact .inl (.inl (.inr ⟨htx, h⟩))
        · exact .inr (.inr ⟨hx', h⟩)
  have hinter :
      ((T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y)) ∩ ((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) =
        T_X ∩ T_Y := by
    ext a
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨((⟨htx, hy⟩ | ⟨htx, hty⟩) | ⟨hx, hty⟩),
        ((⟨htx', hy'⟩ | ⟨htx', hty'⟩) | ⟨hx', hty'⟩)⟩
      · exact (Finset.disjoint_left.1 hY hy hy').elim
      · exact ⟨htx, hty'⟩
      · exact ⟨htx, hty'⟩
      · exact ⟨htx, hty⟩
      · exact ⟨htx, hty⟩
      · exact ⟨htx, hty⟩
      · exact ⟨htx', hty⟩
      · exact ⟨htx', hty⟩
      · exact (Finset.disjoint_left.1 hX hx hx').elim
    · rintro ⟨htx, hty⟩
      exact ⟨.inl (.inr ⟨htx, hty⟩), .inl (.inr ⟨htx, hty⟩)⟩
  rw [← card_union_add_card_inter, hunion, hinter, card_union_add_card_inter]

/-- If `s ⊆ t ∪ u` and `s` is disjoint from `r`, then `#s ≤ #(t \ r) + #(s ∩ u)`. -/
theorem card_le_card_sdiff_add_card_inter {α : Type*} [DecidableEq α]
    {r s t u : Finset α} (hdisj : Disjoint s r) (hsub : s ⊆ t ∪ u) :
    #s ≤ #(t \ r) + #(s ∩ u) := by
  have hsdiff : s \ u ⊆ t \ r :=
    subset_sdiff.2 ⟨sdiff_le_iff'.2 (union_comm t u ▸ hsub), hdisj.mono_left sdiff_subset⟩
  rw [← card_sdiff_add_card_inter s u]
  exact Nat.add_le_add_right (card_le_card hsdiff) _

/-- If `f` on a finset `s` of a linear order increases by at least `A` across every strict step and
every ordered difference is at most `D`, where `-A ≤ D` (which only matters when `s` is empty),
then `#s • A ≤ D + A`. -/
theorem card_nsmul_le_add_of_le_sub {α G : Type*} [LinearOrder α] [AddGroup G] [Preorder G]
    [AddLeftMono G] [AddRightMono G] (s : Finset α) (f : α → G) {A D : G} (hD : -A ≤ D)
    (hsep : ∀ m ∈ s, ∀ n ∈ s, m < n → A ≤ f n - f m)
    (h : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → f n - f m ≤ D) : #s • A ≤ D + A := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simpa only [card_empty, zero_nsmul, neg_add_cancel] using add_le_add_left hD A
  suffices htele : ∀ (t : Finset α) (ht : t.Nonempty),
      (∀ m ∈ t, ∀ n ∈ t, m < n → A ≤ f n - f m) →
      (#t - 1) • A ≤ f (t.max' ht) - f (t.min' ht) by
    have h1 := (htele s hs hsep).trans
      (h _ (min'_mem s hs) _ (max'_mem s hs) (min'_le _ _ (max'_mem s hs)))
    have h2 := add_le_add_left h1 A
    rwa [← succ_nsmul, Nat.sub_add_cancel hs.card_pos] at h2
  intro t
  induction t using Finset.induction_on_max with
  | empty => intro ht; exact (not_nonempty_empty ht).elim
  | insert a t ha ih =>
    intro hne hsep'
    obtain rfl | ht := t.eq_empty_or_nonempty
    · simp
    have hnot : a ∉ t := fun hmem ↦ (ha a hmem).false
    have hmax : (insert a t).max' hne = a := by
      rw [max'_insert _ _ ht, max_eq_left (ha _ (max'_mem t ht)).le]
    have hmin : (insert a t).min' hne = t.min' ht := by
      rw [min'_insert _ _ ht, min_eq_right (ha _ (min'_mem t ht)).le]
    rw [hmax, hmin, card_insert_of_notMem hnot, Nat.add_sub_cancel]
    have hih := ih ht fun m hm n hn ↦ hsep' m (mem_insert_of_mem hm) n (mem_insert_of_mem hn)
    have hstep := hsep' (t.max' ht) (mem_insert_of_mem (max'_mem t ht)) a (mem_insert_self a t)
      (ha _ (max'_mem t ht))
    calc #t • A = A + (#t - 1) • A := by rw [← succ_nsmul', Nat.sub_add_cancel ht.card_pos]
      _ ≤ (f a - f (t.max' ht)) + (f (t.max' ht) - f (t.min' ht)) := add_le_add hstep hih
      _ = f a - f (t.min' ht) := sub_add_sub_cancel ..

/-- If `f` on a finset `s` of a linear order increases by at least `A > 0` across every strict step
and every ordered difference is at most `D`, where `-A ≤ D` (automatic when `s` is nonempty), then
`(#s : K) ≤ D / A + 1`. -/
theorem cast_card_le_div_add_one_of_le_sub {α K : Type*} [LinearOrder α]
    [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K] (s : Finset α) (f : α → K)
    {A D : K} (hA : 0 < A) (hD : -A ≤ D)
    (hsep : ∀ m ∈ s, ∀ n ∈ s, m < n → A ≤ f n - f m)
    (h : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → f n - f m ≤ D) : (#s : K) ≤ D / A + 1 := by
  have hmul : (#s : K) * A ≤ D + A := by
    simpa only [nsmul_eq_mul] using card_nsmul_le_add_of_le_sub s f hD hsep h
  rw [← div_self hA.ne', ← add_div, le_div_iff₀ hA]
  exact hmul

end Finset
