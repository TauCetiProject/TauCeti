/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.Algebra.Order.BigOperators.Sum.MaxSubsetSum
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Pi.Interval

/-!
# Majorization and weak majorization of vectors

For vectors `a b : ι → M` on a finite index type with values in a linearly ordered additive
commutative monoid, `a` is *majorized* by `b` (`a ≺ b`, `TauCeti.Majorizes a b`) when the two
have the same total and every largest subset sum `TauCeti.maxSubsetSum i a` is at most the one
of `b` of the same size; `a` is *weakly submajorized* by `b` (`a ≺_w b`,
`TauCeti.WeaklyMajorizes a b`) when the same holds with the total of `a` at most that of `b`.
The largest subset sums are in `TauCeti.Algebra.Order.BigOperators.Sum.MaxSubsetSum`.

These definitions need no order on the index type and no compatibility of the order with
addition; majorization is then a preorder and invariant under permuting either vector, and it is
weak majorization together with equality of the totals. When addition preserves the order
(`IsOrderedAddMonoid M`), weak majorization is antitone in the smaller vector and monotone in the
larger one, and on `Fin n` majorization is the classical comparison of the prefix sums of the
decreasing rearrangements `x ∘ Tuple.sortDesc x`, which is the dominance order
`TauCeti.Dominates` between them; for antitone tuples no rearrangement is needed. In an ordered
cancellative additive monoid, two vectors majorize each other exactly when one is a permutation
of the other. In an ordered additive group, weak majorization is the comparison of the sums
`∑ j, max (a j - c) 0` at all levels `c`. Over a linearly ordered semifield, the constant vector
with the same total is majorized by every vector.

## Main definitions

* `TauCeti.Majorizes a b`: majorization `a ≺ b`.
* `TauCeti.WeaklyMajorizes a b`: weak submajorization `a ≺_w b`.

## Main results

* `TauCeti.Majorizes.refl`, `TauCeti.Majorizes.trans`, and the same for
  `TauCeti.WeaklyMajorizes`: the preorder structure.
* `TauCeti.Majorizes.weaklyMajorizes`, `TauCeti.WeaklyMajorizes.majorizes`,
  `TauCeti.majorizes_iff_weaklyMajorizes`: majorization is weak majorization with equal totals.
* `TauCeti.majorizes_comp_equiv_iff`, `TauCeti.majorizes_comp_perm_left_iff`,
  `TauCeti.majorizes_comp_perm_right_iff`, and the same for `TauCeti.WeaklyMajorizes`:
  invariance under reindexing and under permuting either vector.
* `TauCeti.WeaklyMajorizes.apply_le`, `TauCeti.WeaklyMajorizes.sup_le_sup`: weak majorization
  bounds the largest coordinate.
* `TauCeti.Majorizes.le_apply`: in an ordered cancellative additive monoid, majorization by `b`
  preserves the lower bounds of the coordinates of `b`.
* `TauCeti.finite_setOf_majorizes`: in a locally finite ordered cancellative additive monoid, only
  finitely many vectors are majorized by a given one.
* `TauCeti.majorizes_add_const_iff`, `TauCeti.weaklyMajorizes_add_const_iff`: in an ordered
  cancellative additive monoid, both relations are invariant under adding the same constant to both
  vectors.
* `TauCeti.Majorizes.smul`, `TauCeti.WeaklyMajorizes.smul`: scaling both vectors by a
  nonnegative scalar.
* `TauCeti.WeaklyMajorizes.mono_left`, `TauCeti.WeaklyMajorizes.mono_right`,
  `TauCeti.WeaklyMajorizes.of_le`: in an ordered additive monoid, weak majorization is antitone
  in the smaller and monotone in the larger vector, and coordinatewise order implies it.
* `TauCeti.WeaklyMajorizes.add`, `TauCeti.Majorizes.add`: in an ordered additive monoid, weak
  majorizations and majorizations by antitone tuples on `Fin n` add.
* `TauCeti.majorizes_iff_prefixSum`, `TauCeti.weaklyMajorizes_iff_prefixSum`,
  `TauCeti.majorizes_iff_dominates`: in an ordered additive monoid, the sorted forms of
  majorization and weak majorization on `Fin n`;
  `TauCeti.majorizes_iff_prefixSum_of_antitone`,
  `TauCeti.weaklyMajorizes_iff_prefixSum_of_antitone`: the same for antitone tuples, without
  rearranging.
* `TauCeti.weaklyMajorizes_iff_forall_sum_max_sub_le`: in an ordered additive group, the
  stop-loss form of weak majorization, `∑ᵢ max (aᵢ - c) 0 ≤ ∑ᵢ max (bᵢ - c) 0` for every level `c`.
* `TauCeti.majorizes_neg_iff`: in an ordered additive group, majorization is invariant under
  negating both vectors.
* `TauCeti.majorizes_natCast_iff_forall_sum_min_le`: for natural-number vectors, majorization of
  their integer casts is equality of totals together with `∑ᵢ min k bᵢ ≤ ∑ᵢ min k aᵢ` for all `k`.
* `TauCeti.majorizes_both_iff_exists_perm`: in an ordered cancellative additive monoid, `a ≺ b`
  and `b ≺ a` exactly when `a` is a permutation of `b`.
* `TauCeti.majorizes_const_sum_div_card`: over a linearly ordered semifield, the constant vector
  with the total of `b` is majorized by `b`.

## References

* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 1.A.1 (p. 8) and 1.A.2 (p. 12).

The definitions follow the shape of Mathlib pull request #41898.
-/

public section

open Finset

namespace TauCeti

variable {ι κ M : Type*} [Fintype ι] [Fintype κ]

/-! ### Majorization -/

section Majorizes

variable [AddCommMonoid M] [LinearOrder M] {a b c : ι → M}

/-- Majorization `a ≺ b`, "`a` is majorized by `b`": the totals of `a` and `b` agree, and every
largest sum of `i` coordinates of `a` is at most that of `b`. -/
structure Majorizes (a b : ι → M) : Prop where
  sum : ∑ j, a j = ∑ j, b j
  sums : ∀ i : Fin (Fintype.card ι), maxSubsetSum i a ≤ maxSubsetSum i b

attribute [grind →] Majorizes.sum

/-- Weak submajorization `a ≺_w b`: the total of `a` is at most that of `b`, and every largest
sum of `i` coordinates of `a` is at most that of `b`. -/
structure WeaklyMajorizes (a b : ι → M) : Prop where
  sum_le : ∑ j, a j ≤ ∑ j, b j
  sums : ∀ i : Fin (Fintype.card ι), maxSubsetSum i a ≤ maxSubsetSum i b

attribute [grind →] WeaklyMajorizes.sum_le

/-- Unfolding `Majorizes`. -/
theorem majorizes_iff :
    Majorizes a b ↔ ∑ j, a j = ∑ j, b j ∧ ∀ i, maxSubsetSum i a ≤ maxSubsetSum i b :=
  ⟨fun h ↦ ⟨h.sum, h.sums⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Unfolding `WeaklyMajorizes`. -/
theorem weaklyMajorizes_iff :
    WeaklyMajorizes a b ↔ ∑ j, a j ≤ ∑ j, b j ∧ ∀ i, maxSubsetSum i a ≤ maxSubsetSum i b :=
  ⟨fun h ↦ ⟨h.sum_le, h.sums⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Majorization is reflexive. -/
@[refl, simp]
theorem Majorizes.refl (a : ι → M) : Majorizes a a :=
  ⟨rfl, fun _ ↦ le_rfl⟩

/-- Majorization is transitive. -/
@[trans]
theorem Majorizes.trans (hab : Majorizes a b) (hbc : Majorizes b c) : Majorizes a c :=
  ⟨hab.sum.trans hbc.sum, fun i ↦ (hab.sums i).trans (hbc.sums i)⟩

/-- Majorization implies weak majorization. -/
theorem Majorizes.weaklyMajorizes (h : Majorizes a b) : WeaklyMajorizes a b :=
  ⟨h.sum.le, h.sums⟩

/-- Weak majorization with equal totals is majorization. -/
theorem WeaklyMajorizes.majorizes (h : WeaklyMajorizes a b) (hsum : ∑ j, a j = ∑ j, b j) :
    Majorizes a b :=
  ⟨hsum, h.sums⟩

/-- Majorization is weak majorization together with equality of the totals. -/
theorem majorizes_iff_weaklyMajorizes :
    Majorizes a b ↔ WeaklyMajorizes a b ∧ ∑ j, a j = ∑ j, b j :=
  ⟨fun h ↦ ⟨h.weaklyMajorizes, h.sum⟩, fun h ↦ h.1.majorizes h.2⟩

/-- Weak majorization is reflexive. -/
@[refl, simp]
theorem WeaklyMajorizes.refl (a : ι → M) : WeaklyMajorizes a a :=
  ⟨le_rfl, fun _ ↦ le_rfl⟩

/-- Weak majorization is transitive. -/
@[trans]
theorem WeaklyMajorizes.trans (hab : WeaklyMajorizes a b) (hbc : WeaklyMajorizes b c) :
    WeaklyMajorizes a c :=
  ⟨hab.sum_le.trans hbc.sum_le, fun i ↦ (hab.sums i).trans (hbc.sums i)⟩

section SMul

variable {R : Type*} [Zero R] [Preorder R] [DistribSMul R M] [PosSMulMono R M] {r : R}

/-- Majorization is preserved by scaling both vectors by a nonnegative scalar. -/
theorem Majorizes.smul (h : Majorizes a b) (hr : 0 ≤ r) : Majorizes (r • a) (r • b) :=
  ⟨by simp only [Pi.smul_apply, ← smul_sum, h.sum], fun i ↦ by
    rw [maxSubsetSum_smul hr, maxSubsetSum_smul hr]
    exact smul_le_smul_of_nonneg_left (h.sums i) hr⟩

/-- Weak majorization is preserved by scaling both vectors by a nonnegative scalar. -/
theorem WeaklyMajorizes.smul (h : WeaklyMajorizes a b) (hr : 0 ≤ r) :
    WeaklyMajorizes (r • a) (r • b) :=
  ⟨by simpa only [Pi.smul_apply, ← smul_sum] using smul_le_smul_of_nonneg_left h.sum_le hr,
    fun i ↦ by
      rw [maxSubsetSum_smul hr, maxSubsetSum_smul hr]
      exact smul_le_smul_of_nonneg_left (h.sums i) hr⟩

end SMul

/-- Majorization is invariant under reindexing both vectors along an equivalence. -/
theorem majorizes_comp_equiv_iff (e : κ ≃ ι) : Majorizes (a ∘ e) (b ∘ e) ↔ Majorizes a b := by
  simp only [majorizes_iff, Function.comp_apply, e.sum_comp]
  refine and_congr_right fun _ ↦ (finCongr (Fintype.card_congr e)).forall_congr' fun i ↦ ?_
  simp only [finCongr_symm, finCongr_apply, maxSubsetSum_comp_equiv]

/-- Weak majorization is invariant under reindexing both vectors along an equivalence. -/
theorem weaklyMajorizes_comp_equiv_iff (e : κ ≃ ι) :
    WeaklyMajorizes (a ∘ e) (b ∘ e) ↔ WeaklyMajorizes a b := by
  simp only [weaklyMajorizes_iff, Function.comp_apply, e.sum_comp]
  refine and_congr_right fun _ ↦ (finCongr (Fintype.card_congr e)).forall_congr' fun i ↦ ?_
  simp only [finCongr_symm, finCongr_apply, maxSubsetSum_comp_equiv]

/-- Majorization is invariant under permuting the coordinates of the smaller vector. -/
@[simp]
theorem majorizes_comp_perm_left_iff (σ : Equiv.Perm ι) : Majorizes (a ∘ σ) b ↔ Majorizes a b := by
  simp only [majorizes_iff, maxSubsetSum_comp_perm, Function.comp_apply, Equiv.sum_comp σ]

/-- Majorization is invariant under permuting the coordinates of the larger vector. -/
@[simp]
theorem majorizes_comp_perm_right_iff (σ : Equiv.Perm ι) :
    Majorizes a (b ∘ σ) ↔ Majorizes a b := by
  simp only [majorizes_iff, maxSubsetSum_comp_perm, Function.comp_apply, Equiv.sum_comp σ]

/-- Weak majorization is invariant under permuting the coordinates of the smaller vector. -/
@[simp]
theorem weaklyMajorizes_comp_perm_left_iff (σ : Equiv.Perm ι) :
    WeaklyMajorizes (a ∘ σ) b ↔ WeaklyMajorizes a b := by
  simp only [weaklyMajorizes_iff, maxSubsetSum_comp_perm, Function.comp_apply, Equiv.sum_comp σ]

/-- Weak majorization is invariant under permuting the coordinates of the larger vector. -/
@[simp]
theorem weaklyMajorizes_comp_perm_right_iff (σ : Equiv.Perm ι) :
    WeaklyMajorizes a (b ∘ σ) ↔ WeaklyMajorizes a b := by
  simp only [weaklyMajorizes_iff, maxSubsetSum_comp_perm, Function.comp_apply, Equiv.sum_comp σ]

/-- An upper bound for the coordinates of `b` bounds the coordinates of every vector weakly
majorized by `b`. -/
theorem WeaklyMajorizes.apply_le (h : WeaklyMajorizes a b) {c : M} (hc : ∀ j, b j ≤ c) (i : ι) :
    a i ≤ c := by
  rcases Nat.lt_or_ge 1 (Fintype.card ι) with hcard | hcard
  · -- With two or more coordinates, compare the largest sums of one coordinate.
    have h1 := h.sums ⟨1, hcard⟩
    rw [maxSubsetSum_of_val_eq_one rfl, maxSubsetSum_of_val_eq_one rfl] at h1
    exact (le_sup' a (mem_univ i)).trans (h1.trans (sup'_le _ _ fun j _ ↦ hc j))
  · -- With one coordinate, compare the totals.
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hcard
    have hs := h.sum_le
    rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i] at hs
    exact hs.trans (hc i)

/-- The largest coordinate of a weakly majorized vector is at most that of the larger vector. -/
theorem WeaklyMajorizes.sup_le_sup [OrderBot M] (h : WeaklyMajorizes a b) :
    univ.sup a ≤ univ.sup b :=
  Finset.sup_le fun i _ ↦ h.apply_le (fun j ↦ le_sup (mem_univ j)) i

/-- A lower bound for the coordinates of `b` bounds the coordinates of every vector majorized by
`b`. -/
theorem Majorizes.le_apply [IsOrderedCancelAddMonoid M] (h : Majorizes a b) {c : M}
    (hc : ∀ j, c ≤ b j) (i : ι) : c ≤ a i := by
  classical
  -- Compare the sum of the coordinates of `a` other than `a i` with the largest sum of as many
  -- coordinates of `b`, which leaves out a single coordinate of `b`.
  have hcard : #(univ.erase i) < Fintype.card ι := card_erase_lt_of_mem (mem_univ i)
  obtain ⟨s, hs, hsum⟩ := exists_sum_eq_maxSubsetSum ⟨_, hcard⟩ b
  obtain ⟨j, hj⟩ : ∃ j, sᶜ = {j} := card_eq_one.mp (by
    grind [card_erase_add_one (mem_univ i), card_add_card_compl s, card_univ])
  refine le_of_add_le_add_right (a := maxSubsetSum ⟨_, hcard⟩ b) ?_
  calc c + maxSubsetSum ⟨_, hcard⟩ b ≤ b j + ∑ l ∈ s, b l := by
        rw [hsum]
        gcongr
        exact hc j
    _ = a i + ∑ l ∈ univ.erase i, a l := by
        rw [add_sum_erase _ _ (mem_univ i), h.sum, ← sum_compl_add_sum s, hj, sum_singleton]
    _ ≤ a i + maxSubsetSum ⟨_, hcard⟩ b := by
        gcongr
        exact (sum_le_maxSubsetSum rfl).trans (h.sums _)

/-- In a locally finite ordered cancellative monoid such as `ℕ` or `ℤ`, only finitely many vectors
are majorized by a given one. -/
theorem finite_setOf_majorizes [IsOrderedCancelAddMonoid M] [LocallyFiniteOrder M] (y : ι → M) :
    {x : ι → M | Majorizes x y}.Finite := by
  classical
  obtain ⟨c, hc⟩ := Finite.exists_ge y
  obtain ⟨d, hd⟩ := Finite.exists_le y
  exact (Set.finite_Icc (fun _ ↦ c) fun _ ↦ d).subset fun _ hx ↦
    ⟨hx.le_apply hc, hx.weaklyMajorizes.apply_le hd⟩

/-- Adding the same constant to all coordinates of both vectors does not affect weak
majorization. -/
@[simp]
theorem weaklyMajorizes_add_const_iff [IsOrderedCancelAddMonoid M] (c : M) :
    WeaklyMajorizes (fun i ↦ a i + c) (fun i ↦ b i + c) ↔ WeaklyMajorizes a b := by
  simp only [weaklyMajorizes_iff, sum_add_distrib, maxSubsetSum_add_const, add_le_add_iff_right]

/-- Adding the same constant to all coordinates of both vectors does not affect majorization. -/
@[simp]
theorem majorizes_add_const_iff [IsOrderedCancelAddMonoid M] (c : M) :
    Majorizes (fun i ↦ a i + c) (fun i ↦ b i + c) ↔ Majorizes a b := by
  simp only [majorizes_iff_weaklyMajorizes, weaklyMajorizes_add_const_iff, sum_add_distrib,
    add_left_inj]

section Ordered

variable [IsOrderedAddMonoid M]

/-- Decreasing the smaller vector coordinatewise preserves weak majorization. -/
theorem WeaklyMajorizes.mono_left (hbc : WeaklyMajorizes b c) (hab : a ≤ b) :
    WeaklyMajorizes a c :=
  ⟨(sum_le_sum fun j _ ↦ hab j).trans hbc.sum_le,
    fun i ↦ (maxSubsetSum_mono i hab).trans (hbc.sums i)⟩

/-- Increasing the larger vector coordinatewise preserves weak majorization. -/
theorem WeaklyMajorizes.mono_right (hab : WeaklyMajorizes a b) (hbc : b ≤ c) :
    WeaklyMajorizes a c :=
  ⟨hab.sum_le.trans (sum_le_sum fun j _ ↦ hbc j),
    fun i ↦ (hab.sums i).trans (maxSubsetSum_mono i hbc)⟩

/-- A coordinatewise smaller vector is weakly majorized. -/
theorem WeaklyMajorizes.of_le (hab : a ≤ b) : WeaklyMajorizes a b :=
  (WeaklyMajorizes.refl b).mono_left hab

variable {n : ℕ}

/-- For antitone tuples, `x ≺_w y` exactly when every prefix sum of `x` is at most that of `y`. -/
theorem weaklyMajorizes_iff_prefixSum_of_antitone {x y : Fin n → M} (hx : Antitone x)
    (hy : Antitone y) : WeaklyMajorizes x y ↔ ∀ k, prefixSum k x ≤ prefixSum k y := by
  simp only [weaklyMajorizes_iff, hx.maxSubsetSum_eq_prefixSum, hy.maxSubsetSum_eq_prefixSum]
  rw [Fin.forall_iff, Fintype.card_fin]
  refine ⟨fun h k ↦ ?_, fun h ↦ ⟨?_, fun i _ ↦ h i⟩⟩
  · rcases lt_or_ge k n with hk | hk
    · exact h.2 k hk
    · simpa only [prefixSum_of_le hk] using h.1
  · simpa only [prefixSum_of_le le_rfl] using h n

/-- For antitone tuples, `x ≺ y` exactly when every prefix sum of `x` is at most that of `y`,
and the totals agree. -/
theorem majorizes_iff_prefixSum_of_antitone {x y : Fin n → M} (hx : Antitone x)
    (hy : Antitone y) :
    Majorizes x y ↔ (∀ k, prefixSum k x ≤ prefixSum k y) ∧ ∑ i, x i = ∑ i, y i := by
  rw [majorizes_iff_weaklyMajorizes, weaklyMajorizes_iff_prefixSum_of_antitone hx hy]

/-- **Weak majorizations by antitone tuples add.** If `x ≺_w z` and `y ≺_w w` with `z` and `w`
antitone, then `x + y ≺_w z + w`. -/
theorem WeaklyMajorizes.add {x y z w : Fin n → M} (hxz : WeaklyMajorizes x z)
    (hyw : WeaklyMajorizes y w) (hz : Antitone z) (hw : Antitone w) :
    WeaklyMajorizes (x + y) (z + w) := by
  refine ⟨by simpa only [Pi.add_apply, sum_add_distrib] using add_le_add hxz.sum_le hyw.sum_le,
    fun i ↦ ?_⟩
  calc maxSubsetSum i (x + y) ≤ maxSubsetSum i x + maxSubsetSum i y := maxSubsetSum_add_le i x y
    _ ≤ maxSubsetSum i z + maxSubsetSum i w := add_le_add (hxz.sums i) (hyw.sums i)
    _ = prefixSum i (z + w) := by
      rw [hz.maxSubsetSum_eq_prefixSum, hw.maxSubsetSum_eq_prefixSum, prefixSum_add]
    _ = maxSubsetSum i (z + w) := ((hz.add hw).maxSubsetSum_eq_prefixSum i).symm

/-- **Majorizations by antitone tuples add.** If `x ≺ z` and `y ≺ w` with `z` and `w` antitone, then
`x + y ≺ z + w`. -/
theorem Majorizes.add {x y z w : Fin n → M} (hxz : Majorizes x z) (hyw : Majorizes y w)
    (hz : Antitone z) (hw : Antitone w) : Majorizes (x + y) (z + w) :=
  (hxz.weaklyMajorizes.add hyw.weaklyMajorizes hz hw).majorizes <| by
    simp only [Pi.add_apply, sum_add_distrib, hxz.sum, hyw.sum]

/-- **Sorted form of weak majorization.** On `Fin n`, `x ≺_w y` exactly when every prefix sum
of the decreasing rearrangement of `x` is at most that of `y`. -/
theorem weaklyMajorizes_iff_prefixSum (x y : Fin n → M) :
    WeaklyMajorizes x y ↔
      ∀ k, prefixSum k (x ∘ Tuple.sortDesc x) ≤ prefixSum k (y ∘ Tuple.sortDesc y) := by
  rw [← weaklyMajorizes_iff_prefixSum_of_antitone (Tuple.antitone_sortDesc x)
    (Tuple.antitone_sortDesc y), weaklyMajorizes_comp_perm_left_iff,
    weaklyMajorizes_comp_perm_right_iff]

/-- **Sorted form of majorization.** On `Fin n`, `x ≺ y` exactly when every prefix sum of the
decreasing rearrangement of `x` is at most that of `y`, and the totals agree. -/
theorem majorizes_iff_prefixSum (x y : Fin n → M) :
    Majorizes x y ↔
      (∀ k, prefixSum k (x ∘ Tuple.sortDesc x) ≤ prefixSum k (y ∘ Tuple.sortDesc y)) ∧
        ∑ i, x i = ∑ i, y i := by
  rw [majorizes_iff_weaklyMajorizes, weaklyMajorizes_iff_prefixSum]

/-- On `Fin n`, `x ≺ y` exactly when the decreasing rearrangement of `x` is below that of `y` in
the dominance order. -/
theorem majorizes_iff_dominates (x y : Fin n → M) :
    Majorizes x y ↔ Dominates (x ∘ Tuple.sortDesc x) (y ∘ Tuple.sortDesc y) := by
  rw [majorizes_iff_prefixSum, dominates_iff_forall_prefixSum_le, and_comm]
  -- The totals of the rearrangements are the totals of `x` and `y`, in the other order.
  simp only [Function.comp_apply, Equiv.sum_comp]
  exact and_congr_left' eq_comm

end Ordered

/-- **The stop-loss form of weak majorization**: in an ordered additive group, `x ≺_w y` exactly
when `∑ᵢ max (xᵢ - c) 0 ≤ ∑ᵢ max (yᵢ - c) 0` for every level `c`. -/
theorem weaklyMajorizes_iff_forall_sum_max_sub_le {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] (x y : ι → M) :
    WeaklyMajorizes x y ↔ ∀ c, ∑ i, max (x i - c) 0 ≤ ∑ i, max (y i - c) 0 := by
  classical
  refine ⟨fun h c ↦ ?_, fun h ↦ ⟨?_, fun k ↦ ?_⟩⟩
  · -- The coordinates of `x` above `c` form one subset whose sum is controlled by `y`.
    set S := univ.filter fun i ↦ c < x i
    have hx : ∑ i, max (x i - c) 0 = ∑ i ∈ S, x i - #S • c := by
      rw [← sum_const, ← sum_sub_distrib, sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · exact max_eq_left (sub_nonneg.2 hi.le)
      · exact max_eq_right (sub_nonpos.2 (not_lt.1 hi))
    rw [hx, sub_le_iff_le_add]
    rcases (card_le_univ S).lt_or_eq with hlt | heq
    · calc ∑ i ∈ S, x i ≤ maxSubsetSum ⟨#S, hlt⟩ x := sum_le_maxSubsetSum rfl
        _ ≤ maxSubsetSum ⟨#S, hlt⟩ y := h.sums _
        _ ≤ _ := maxSubsetSum_le_sum_max_sub_add _ y c
    · rw [eq_univ_of_card S heq, ← sum_const, ← sum_add_distrib]
      exact h.sum_le.trans (sum_le_sum fun i _ ↦ sub_le_iff_le_add.1 (le_max_left _ _))
  · -- At a level below every coordinate of `y`, the stop-loss sums give the totals.
    obtain ⟨c, hc⟩ := Finite.exists_ge y
    have h1 : ∑ i, (x i - c) ≤ ∑ i, max (x i - c) 0 := sum_le_sum fun i _ ↦ le_max_left _ _
    have := (h1.trans (h c)).trans_eq (sum_max_sub_eq_of_le fun i _ ↦ hc i)
    rwa [sum_sub_distrib, sum_sub_distrib, sub_le_sub_iff_right] at this
  · -- The largest sums of `k` coordinates through the attained stop-loss bound.
    obtain ⟨c, hc⟩ := exists_sum_max_sub_add_eq_maxSubsetSum k y
    calc maxSubsetSum k x ≤ ∑ j, max (x j - c) 0 + (k : ℕ) • c :=
          maxSubsetSum_le_sum_max_sub_add k x c
      _ ≤ ∑ j, max (y j - c) 0 + (k : ℕ) • c := add_le_add_left (h c) _
      _ = maxSubsetSum k y := hc

/-- Negating both vectors does not affect majorization. -/
@[simp]
theorem majorizes_neg_iff {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    {x y : ι → M} : Majorizes (-x) (-y) ↔ Majorizes x y := by
  suffices H : ∀ {x y : ι → M}, Majorizes x y → Majorizes (-x) (-y) from
    ⟨fun h ↦ by simpa only [neg_neg] using H h, H⟩
  intro x y h
  -- The stop-loss sums of `-z` at the level `c` are those of `z` at `-c` minus a linear term.
  have key (z : ι → M) (c : M) :
      ∑ i, max ((-z) i - c) 0 = ∑ i, max (z i - -c) 0 - ∑ i, (z i - -c) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Pi.neg_apply, show -z i - c = -(z i - -c) by rw [sub_neg_eq_add, neg_add'],
      eq_sub_iff_add_eq']
    exact (sub_eq_iff_eq_add.mp (max_zero_sub_max_neg_zero_eq_self _)).symm
  refine ((weaklyMajorizes_iff_forall_sum_max_sub_le _ _).mpr fun c ↦ ?_).majorizes
    (by simp [h.sum])
  rw [key, key, sum_sub_distrib, sum_sub_distrib, h.sum]
  exact sub_le_sub_right
    ((weaklyMajorizes_iff_forall_sum_max_sub_le _ _).mp h.weaklyMajorizes _) _

/-- For vectors of natural numbers, majorization of the associated integer vectors is equality of
the totals together with `∑ᵢ min k yᵢ ≤ ∑ᵢ min k xᵢ` for every natural number `k`. -/
theorem majorizes_natCast_iff_forall_sum_min_le {x y : ι → ℕ} :
    Majorizes (fun i ↦ (x i : ℤ)) (fun i ↦ (y i : ℤ)) ↔
      ∑ i, x i = ∑ i, y i ∧ ∀ k, ∑ i, min k (y i) ≤ ∑ i, min k (x i) := by
  have key (z : ι → ℕ) (k : ℕ) :
      ∑ i, max ((z i : ℤ) - k) 0 = (∑ i, z i : ℕ) - (∑ i, min k (z i) : ℕ) := by
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by omega
  rw [majorizes_iff_weaklyMajorizes, weaklyMajorizes_iff_forall_sum_max_sub_le, and_comm]
  refine (and_congr_left' (by norm_cast)).trans (and_congr_right fun hsum ↦
    ⟨fun h k ↦ ?_, fun h c ↦ ?_⟩)
  · have := h k
    rw [key, key] at this
    omega
  · obtain ⟨k, rfl⟩ | hc := em (∃ k : ℕ, (k : ℤ) = c)
    · rw [key, key]
      have := h k
      omega
    · -- Below zero the truncation has no effect.
      have hc' (z : ι → ℕ) : ∑ i, max ((z i : ℤ) - c) 0 = ∑ i, ((z i : ℤ) - c) :=
        sum_max_sub_eq_of_le fun i _ ↦ by
          by_contra! hi
          exact hc ⟨c.toNat, by omega⟩
      rw [hc', hc', sum_sub_distrib, sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsum]

/-- Two vectors majorize each other exactly when one is a permutation of the other. -/
theorem majorizes_both_iff_exists_perm [IsOrderedCancelAddMonoid M] {x y : ι → M} :
    Majorizes x y ∧ Majorizes y x ↔ ∃ σ : Equiv.Perm ι, x = y ∘ σ := by
  refine ⟨fun ⟨hxy, hyx⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · -- Transport to `Fin n`, where the decreasing rearrangements are equal by antisymmetry of
    -- the dominance order.
    let e := (Fintype.equivFin ι).symm
    rw [← majorizes_comp_equiv_iff e, majorizes_iff_dominates] at hxy hyx
    have h := Dominates.antisymm hxy hyx
    refine ⟨e.permCongr (Tuple.sortDesc (y ∘ e) * (Tuple.sortDesc (x ∘ e))⁻¹), funext fun j ↦ ?_⟩
    have hj := congrFun h ((Tuple.sortDesc (x ∘ e))⁻¹ (e.symm j))
    simpa [Equiv.permCongr_apply, Equiv.Perm.mul_apply] using hj
  · subst hσ
    simp only [majorizes_comp_perm_left_iff, majorizes_comp_perm_right_iff, and_self,
      Majorizes.refl]

/-- Over a linearly ordered semifield, the constant vector with the same total as `b` is
majorized by `b`. -/
theorem majorizes_const_sum_div_card {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] (b : ι → K) :
    Majorizes (fun _ ↦ (∑ j, b j) / Fintype.card ι) b := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨by simp, fun i ↦ absurd (Fintype.card_pos_iff.mp (Fin.pos i)) (not_nonempty_iff.mpr hι)⟩
  have hcard : (0 : K) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨by simp [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'], fun i ↦ ?_⟩
  have h := nsmul_sum_le_card_nsmul_maxSubsetSum i b
  rw [maxSubsetSum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀' hcard]
  rwa [nsmul_eq_mul, nsmul_eq_mul] at h

end Majorizes

end TauCeti
