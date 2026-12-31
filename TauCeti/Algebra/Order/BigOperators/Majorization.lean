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
import Mathlib.Algebra.Order.Pi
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
* `TauCeti.WeaklyMajorizes.sup_le_sup`: weak majorization bounds the largest coordinate.
* `TauCeti.finite_setOf_majorizes`: in a locally finite ordered cancellative additive monoid, only
  finitely many vectors are majorized by a given one.
* `TauCeti.majorizes_add_const_iff`, `TauCeti.weaklyMajorizes_add_const_iff`: in an ordered
  cancellative additive monoid, both relations are invariant under adding the same constant to both
  vectors.
* `TauCeti.Majorizes.smul`, `TauCeti.WeaklyMajorizes.smul`: scaling both vectors by a
  nonnegative scalar.
* `StrictMono.majorizes_comp_iff`, `StrictMono.weaklyMajorizes_comp_iff`: a strictly monotone
  additive map, such as the inclusion of the integers in the rationals, preserves and reflects
  majorization and weak majorization.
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
* `TauCeti.majorizes_iff_forall_sum_min_le`: in an ordered additive group, `a ≺ b` means that the
  totals agree and `∑ᵢ min c bᵢ ≤ ∑ᵢ min c aᵢ` for every level `c`.
* `TauCeti.Majorizes.apply_le`, `TauCeti.Majorizes.le_apply`: bounds for the coordinates of `b`
  are bounds for the coordinates of `a` when `a ≺ b`; for upper bounds weak majorization is enough
  (`TauCeti.WeaklyMajorizes.apply_le`).
* `TauCeti.majorizes_const_iff`, `TauCeti.majorizes_single_iff`: the vectors majorized by a
  constant vector, and by a vector with a single nonzero coordinate `c ≥ 0`.
* `TauCeti.Majorizes.neg`, `TauCeti.majorizes_neg_iff`: in an ordered additive group, negating both
  vectors preserves majorization.
* `TauCeti.Majorizes.sum_sum_max_sub_le`: in an ordered additive group, `a ≺ b` implies
  `∑ᵢ ∑ⱼ max (aⱼ - aᵢ) 0 ≤ ∑ᵢ ∑ⱼ max (bⱼ - bᵢ) 0`.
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

/-- Majorization `a ≺ b`: the totals of `a` and `b` agree, and every largest sum of `i` coordinates
of `a` is at most that of `b`. `Majorizes a b` reads "`a` is majorized by `b`", so `b` is the vector
that majorizes. -/
structure Majorizes (a b : ι → M) : Prop where
  sum : ∑ j, a j = ∑ j, b j
  sums : ∀ i : Fin (Fintype.card ι), maxSubsetSum i a ≤ maxSubsetSum i b

attribute [grind →] Majorizes.sum

/-- Weak submajorization `a ≺_w b`: the total of `a` is at most that of `b`, and every largest
sum of `i` coordinates of `a` is at most that of `b`. `WeaklyMajorizes a b` reads "`a` is weakly
submajorized by `b`". -/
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

/-- **Strictly monotone additive maps preserve and reflect majorization**: applying such a map to
the entries of both vectors does not change whether one majorizes the other. -/
theorem _root_.StrictMono.majorizes_comp_iff {N : Type*} [AddCommMonoid N]
    [LinearOrder N] {f : M →+ N} (hf : StrictMono f) :
    Majorizes (f ∘ a) (f ∘ b) ↔ Majorizes a b := by
  simp only [majorizes_iff, hf.monotone.maxSubsetSum_comp, hf.le_iff_le, Function.comp_apply,
    ← map_sum, hf.injective.eq_iff]

/-- Strictly monotone additive maps preserve and reflect weak majorization. -/
theorem _root_.StrictMono.weaklyMajorizes_comp_iff {N : Type*} [AddCommMonoid N]
    [LinearOrder N] {f : M →+ N} (hf : StrictMono f) :
    WeaklyMajorizes (f ∘ a) (f ∘ b) ↔ WeaklyMajorizes a b := by
  simp only [weaklyMajorizes_iff, hf.monotone.maxSubsetSum_comp, hf.le_iff_le, Function.comp_apply,
    ← map_sum]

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

/-- An upper bound for all coordinates of `b` bounds all coordinates of a vector weakly majorized
by `b`. -/
theorem WeaklyMajorizes.apply_le {c : M} (h : WeaklyMajorizes a b) (hb : ∀ j, b j ≤ c) (i : ι) :
    a i ≤ c := by
  rcases Nat.lt_or_ge 1 (Fintype.card ι) with hc | hc
  · -- With two or more coordinates, compare the largest sums of one coordinate.
    have h₁ := h.sums ⟨1, hc⟩
    rw [maxSubsetSum_of_val_eq_one rfl, maxSubsetSum_of_val_eq_one rfl] at h₁
    exact (le_sup' a (mem_univ i)).trans (h₁.trans (sup'_le _ _ fun j _ ↦ hb j))
  · -- With one coordinate, compare the totals.
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hc
    have hs := h.sum_le
    rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i] at hs
    exact hs.trans (hb i)

/-- The largest coordinate of a weakly majorized vector is at most that of the larger vector. -/
theorem WeaklyMajorizes.sup_le_sup [OrderBot M] (h : WeaklyMajorizes a b) :
    univ.sup a ≤ univ.sup b :=
  Finset.sup_le fun i _ ↦ h.apply_le (fun j ↦ le_sup (mem_univ j)) i

/-- An upper bound for all coordinates of `b` bounds all coordinates of a vector majorized
by `b`. -/
theorem Majorizes.apply_le {c : M} (h : Majorizes a b) (hb : ∀ j, b j ≤ c) (i : ι) : a i ≤ c :=
  h.weaklyMajorizes.apply_le hb i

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

/-- A lower bound for all coordinates of `b` is a lower bound for all coordinates of a vector
majorized by `b`. -/
theorem Majorizes.le_apply [IsOrderedCancelAddMonoid M] {c : M} (h : Majorizes a b)
    (hb : ∀ j, c ≤ b j) (i : ι) : c ≤ a i := by
  -- Compare the last coordinates of the decreasing rearrangements.
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  let e := (Fintype.equivFinOfCardEq hn).symm
  rw [← majorizes_comp_equiv_iff e, majorizes_iff_dominates] at h
  exact (hb _).trans <| by
    simpa using h.apply_last_le_apply (Tuple.antitone_sortDesc _)
      ((Tuple.sortDesc (a ∘ e)).symm (e.symm i))

/-- A vector is majorized by a constant vector only if it is equal to it. -/
@[simp]
theorem majorizes_const_iff [IsOrderedCancelAddMonoid M] {c : M} :
    Majorizes a (fun _ ↦ c) ↔ a = fun _ ↦ c :=
  ⟨fun h ↦ funext fun i ↦ (h.apply_le (fun _ ↦ le_rfl) i).antisymm (h.le_apply (fun _ ↦ le_rfl) i),
    fun h ↦ h ▸ .refl _⟩

/-- A vector is majorized by zero only if it is zero. -/
@[simp]
theorem majorizes_zero_iff [IsOrderedCancelAddMonoid M] : Majorizes a 0 ↔ a = 0 :=
  majorizes_const_iff

/-- The vectors majorized by a vector with a single nonzero coordinate `c ≥ 0` are the
nonnegative vectors with sum `c`. -/
theorem majorizes_single_iff [IsOrderedCancelAddMonoid M] [DecidableEq ι] {i : ι} {c : M}
    (hc : 0 ≤ c) : Majorizes a (Pi.single i c) ↔ 0 ≤ a ∧ ∑ j, a j = c := by
  refine ⟨fun h ↦ ⟨fun j ↦ h.le_apply (fun k ↦ ?_) j, by simpa using h.sum⟩, fun ⟨ha, hsum⟩ ↦ ?_⟩
  · exact (Pi.single_nonneg.2 hc : (0 : ι → M) ≤ Pi.single i c) k
  refine ⟨by simpa using hsum, fun k ↦ maxSubsetSum_le_iff.2 fun s hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [maxSubsetSum_of_val_eq_zero (by simpa using hs.symm)]
  -- Compare `s` with a set of the same size containing `i`.
  obtain ⟨u, hiu, -, hu⟩ := exists_subsuperset_card_eq (subset_univ {i})
    (by simpa using hne.card_pos) (card_le_univ s)
  calc ∑ j ∈ s, a j ≤ ∑ j, a j := sum_le_univ_sum_of_nonneg ha
    _ = ∑ j ∈ u, (Pi.single i c : ι → M) j := by simp [hsum, singleton_subset_iff.1 hiu]
    _ ≤ _ := sum_le_maxSubsetSum (hu.trans hs)

/-- In a locally finite ordered cancellative monoid such as `ℕ` or `ℤ`, only finitely many vectors
are majorized by a given one. -/
theorem finite_setOf_majorizes [IsOrderedCancelAddMonoid M] [LocallyFiniteOrder M] (y : ι → M) :
    {x : ι → M | Majorizes x y}.Finite := by
  classical
  obtain ⟨c, hc⟩ := Finite.exists_ge y
  obtain ⟨d, hd⟩ := Finite.exists_le y
  exact (Set.finite_Icc (fun _ ↦ c) fun _ ↦ d).subset fun _ hx ↦
    ⟨hx.le_apply hc, hx.apply_le hd⟩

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

/-- **The truncated-sum form of majorization**: in an ordered additive group, `x ≺ y` exactly when
`x` and `y` have the same total and `∑ᵢ min c yᵢ ≤ ∑ᵢ min c xᵢ` for every level `c`. -/
theorem majorizes_iff_forall_sum_min_le {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {x y : ι → M} :
    Majorizes x y ↔ ∑ i, x i = ∑ i, y i ∧ ∀ c, ∑ i, min c (y i) ≤ ∑ i, min c (x i) := by
  have key (z : ι → M) (c : M) : ∑ i, max (z i - c) 0 = ∑ i, z i - ∑ i, min c (z i) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [← sub_self (z i), max_sub_sub_left]
  rw [majorizes_iff_weaklyMajorizes, weaklyMajorizes_iff_forall_sum_max_sub_le, and_comm]
  refine and_congr_right fun h ↦ forall_congr' fun c ↦ ?_
  rw [key, key, h, sub_le_sub_iff_left]

/-- Majorization is preserved by negating both vectors. -/
theorem Majorizes.neg {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    {a b : ι → M} (h : Majorizes a b) : Majorizes (-a) (-b) := by
  -- On `Fin n`, reversing and negating the decreasing rearrangement of `x` gives that of `-x`.
  let e := (Fintype.equivFin ι).symm
  have anti (x : ι → M) :
      Antitone fun i : Fin _ ↦ -((x ∘ e) ∘ Tuple.sortDesc (x ∘ e)) i.rev :=
    fun _ _ hij ↦ neg_le_neg (Tuple.antitone_sortDesc (x ∘ e) (Fin.rev_le_rev.2 hij))
  rw [← majorizes_comp_equiv_iff e, majorizes_iff_dominates] at h
  obtain ⟨hsum, hle⟩ := dominates_iff_forall_prefixSum_le.1 h.neg_comp_rev
  have key := (majorizes_iff_prefixSum_of_antitone (anti a) (anti b)).2 ⟨hle, hsum.symm⟩
  rw [← majorizes_comp_equiv_iff e,
    ← majorizes_comp_perm_left_iff (Fin.revPerm.trans (Tuple.sortDesc (a ∘ e))),
    ← majorizes_comp_perm_right_iff (Fin.revPerm.trans (Tuple.sortDesc (b ∘ e)))]
  simpa [Function.comp_def] using key

/-- Negating both vectors does not change majorization. -/
@[simp]
theorem majorizes_neg_iff {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    {a b : ι → M} : Majorizes (-a) (-b) ↔ Majorizes a b :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

/-- The sum of the positive differences of the coordinates is monotone for majorization: if
`a ≺ b`, then `∑ᵢ ∑ⱼ max (aⱼ - aᵢ) 0 ≤ ∑ᵢ ∑ⱼ max (bⱼ - bᵢ) 0`. -/
theorem Majorizes.sum_sum_max_sub_le {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {a b : ι → M} (h : Majorizes a b) :
    ∑ i, ∑ j, max (a j - a i) 0 ≤ ∑ i, ∑ j, max (b j - b i) 0 := by
  have hswap (x y : ι → M) :
      ∑ i, ∑ j, max (y j - x i) 0 = ∑ j, ∑ i, max ((-x) i - -y j) 0 := by
    rw [sum_comm]
    simp only [Pi.neg_apply, neg_sub_neg]
  -- Replace the larger entry of each difference first, and the smaller entry afterwards.
  calc ∑ i, ∑ j, max (a j - a i) 0
    _ ≤ ∑ i, ∑ j, max (b j - a i) 0 := sum_le_sum fun i _ ↦
      (weaklyMajorizes_iff_forall_sum_max_sub_le a b).1 h.weaklyMajorizes (a i)
    _ = ∑ j, ∑ i, max ((-a) i - -b j) 0 := hswap a b
    _ ≤ ∑ j, ∑ i, max ((-b) i - -b j) 0 := sum_le_sum fun j _ ↦
      (weaklyMajorizes_iff_forall_sum_max_sub_le (-a) (-b)).1 h.neg.weaklyMajorizes (-b j)
    _ = ∑ i, ∑ j, max (b j - b i) 0 := (hswap b b).symm

/-- For vectors of natural numbers, majorization of the associated integer vectors is equality of
the totals together with `∑ᵢ min k yᵢ ≤ ∑ᵢ min k xᵢ` for every natural number `k`. -/
theorem majorizes_natCast_iff_forall_sum_min_le {x y : ι → ℕ} :
    Majorizes (fun i ↦ (x i : ℤ)) (fun i ↦ (y i : ℤ)) ↔
      ∑ i, x i = ∑ i, y i ∧ ∀ k, ∑ i, min k (y i) ≤ ∑ i, min k (x i) := by
  rw [majorizes_iff_forall_sum_min_le]
  refine and_congr (by norm_cast) ⟨fun h k ↦ by exact_mod_cast h k, fun h c ↦ ?_⟩
  rcases le_or_gt 0 c with hc | hc
  · lift c to ℕ using hc
    exact_mod_cast h c
  · -- A negative level truncates every coordinate to the same value.
    have hmin (m : ℕ) : min c (m : ℤ) = c := by omega
    simp only [hmin, le_refl]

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

/-- A vector in `[0, 1]^ι` whose entries sum to `#s` is majorized by the indicator of `s`. -/
theorem majorizes_indicator_one {A : Type*} [AddCommMonoidWithOne A] [LinearOrder A]
    [IsOrderedAddMonoid A] {d : ι → A} (h0 : 0 ≤ d) (h1 : d ≤ 1) {s : Finset ι}
    (hd : ∑ i, d i = #s) : Majorizes d ((s : Set ι).indicator 1) := by
  classical
  have hsum (t : Finset ι) : ∑ i ∈ t, (s : Set ι).indicator (1 : ι → A) i = #(t ∩ s) := by
    simp [Set.indicator_apply]
  refine majorizes_iff.2 ⟨by rw [hd, hsum, univ_inter], fun m ↦ maxSubsetSum_le_iff.2 fun t ht ↦ ?_⟩
  -- Compare with a set of the same size that is contained in `s` or contains `s`.
  obtain ⟨u, hu, hle⟩ : ∃ u : Finset ι, #u = #t ∧ ∑ i ∈ t, d i ≤ #(u ∩ s) := by
    rcases le_total #t #s with h | h
    · obtain ⟨u, hus, hu⟩ := exists_subset_card_eq h
      refine ⟨u, hu, ?_⟩
      rw [inter_eq_left.2 hus, hu]
      simpa using sum_le_card_nsmul t d 1 fun i _ ↦ h1 i
    · obtain ⟨u, hsu, hu⟩ := exists_superset_card_eq h t.card_le_univ
      refine ⟨u, hu, ?_⟩
      rw [inter_eq_right.2 hsu, ← hd]
      exact sum_le_univ_sum_of_nonneg h0
  exact (hle.trans_eq (hsum u).symm).trans (sum_le_maxSubsetSum (hu.trans ht))

end Majorizes

end TauCeti
