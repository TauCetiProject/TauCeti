/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Order
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Finite sums of pointwise minima and truncations

In a canonically ordered additive monoid with ordered subtraction, a finite family `f` splits
against a second family `g` into the part `min (f x) (g x)` matched by `g` and the excess
`f x - g x` above `g`, so the sums of these two parts add up to the sum of `f`. In a linearly
ordered additive commutative group, subtracting twice the matched sum `∑ x ∈ s, min (f x) (g x)`
from `∑ x ∈ s, f x + ∑ x ∈ s, g x` gives the `L¹` distance `∑ x ∈ s, |f x - g x|`; in particular,
when `f` and `g` have the same sum `S` over a linearly ordered field, `S - ∑ x ∈ s, min (f x) (g x)`
equals `(∑ x ∈ s, |f x - g x|) / 2`.

For a finite family `c` of natural numbers, the truncated sums `∑ l, min k (c l)` count the boxes
in the first `k` columns of the Young diagram with rows `c l`. Their second differences count
the members of the family in a range: for `p < q`, the combination of the truncated sums at
`p + 1`, `q - 1`, `p` and `q` is the number of members strictly between `p` and `q`. In
particular the truncated sums determine a finite family of positive natural numbers up to
reindexing; this is the counting step in the uniqueness of elementary divisors.

For the uniform range `0, …, S - 1`, twice the truncated sum `2 * ∑ s ∈ range S, min k s` is bounded
below by the quadratic `2 * S * k - k ^ 2 - k` in any ordered ring (with equality for `k ≤ S`).

## Main results

* `Finset.sum_min_add_sum_tsub`: the matched part and the excess add up to the total.
* `Finset.sum_add_sum_sub_two_nsmul_sum_min`: the sum of two families minus twice the sum of their
  pointwise minima equals their `L¹` distance.
* `Finset.sub_sum_min_eq_sum_abs_div_two`: for two families with common sum `S`, `S` minus the sum
  of their pointwise minima is half their `L¹` distance.
* `Finset.sum_le_sum_of_forall_sum_min_le`: truncated sums control the total.
* `Finset.forall_min_le_sum_min_iff`: an element is at most a sum exactly when its truncations are
  at most the truncated sums.
* `Finset.sum_min_add_one`, `Multiset.sum_map_min_add_one`: the first-difference identity for
  truncated sums.
* `Finset.sum_eq_sum_ite_add_card_filter`, `Finset.sum_min_add_one_eq_sum_min_ite_add_card_filter`:
  removing one box from each of some nonempty rows of a Young diagram, counted in all columns or
  in the first `k + 1` columns.
* `Finset.sum_min_eq_sum_range_card_filter_lt`: a truncated sum is a sum of column lengths.
* `Finset.sum_map_min_filter_ne_zero`: zero members do not contribute to truncated sums.
* `Finset.sum_min_add_sum_min_eq`: the second-difference identity for truncated sums.
* `Fintype.exists_equiv_of_forall_sum_min_eq`: two finite families of positive natural numbers
  with the same truncated sums agree up to a bijection of their index types.
* `Finset.exists_ne_forall_sum_min_lt`: if the sum of a family `a` is at most that of a family
  `b` and, for some `k`, the column count of `b` is strictly smaller than that of `a`, then two
  distinct members `a j ≤ a i` of `a` keep the inequality strict for all `a j ≤ k ≤ a i`.
  Moving a box between these two rows is the key step in generating dominance of partitions by
  box moves.
* `Finset.two_mul_sum_range_min_eq`, `Finset.two_mul_sum_range_min_eq_of_le`,
  `Finset.le_two_mul_sum_range_min`: exact formula `2 * S * m - m ^ 2 - m` with `m = min k S` for
  `2 * ∑ s ∈ range S, min k s` in any ring, its `k ≤ S` case, and the general quadratic lower bound
  `2 * S * k - k ^ 2 - k ≤ 2 * ∑ s ∈ range S, min k s` in any ordered ring.
-/

public section

namespace Finset

variable {α ι κ : Type*}

/-- The mass of `f` matched by `g` and the mass of `f` above `g` add up to `f`. -/
theorem sum_min_add_sum_tsub {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] [Sub M] [OrderedSub M] (s : Finset ι) (f g : ι → M) :
    ∑ x ∈ s, min (f x) (g x) + ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x := by
  simp_rw [← sum_add_distrib, add_comm (min _ _), tsub_add_min]

/-- If the truncated sums of `f` are bounded by those of `g`, then so is the sum of `f` by that of
`g`: truncating above every member of both families changes neither sum. -/
theorem sum_le_sum_of_forall_sum_min_le {M : Type*} [AddCommMonoid M] [LinearOrder M]
    {s : Finset ι} {t : Finset κ} {f : ι → M} {g : κ → M}
    (h : ∀ k, ∑ i ∈ s, min k (f i) ≤ ∑ l ∈ t, min k (g l)) :
    ∑ i ∈ s, f i ≤ ∑ l ∈ t, g l := by
  classical
  obtain ⟨k, hk⟩ := (s.image f ∪ t.image g).exists_le
  have hf : ∀ i ∈ s, f i ≤ k := fun i hi ↦ hk _ (mem_union_left _ (mem_image_of_mem f hi))
  have hg : ∀ l ∈ t, g l ≤ k := fun l hl ↦ hk _ (mem_union_right _ (mem_image_of_mem g hl))
  calc ∑ i ∈ s, f i = ∑ i ∈ s, min k (f i) := sum_congr rfl fun i hi ↦ (min_eq_right (hf i hi)).symm
    _ ≤ ∑ l ∈ t, min k (g l) := h k
    _ = ∑ l ∈ t, g l := sum_congr rfl fun l hl ↦ min_eq_right (hg l hl)

/-- The truncations of a single element `c` are bounded by the truncated sums of `g` exactly when
`c` is at most the sum of `g`. -/
theorem forall_min_le_sum_min_iff {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] {t : Finset κ} {c : M} {g : κ → M} :
    (∀ k, min k c ≤ ∑ l ∈ t, min k (g l)) ↔ c ≤ ∑ l ∈ t, g l := by
  have := CanonicallyOrderedAdd.toIsOrderedAddMonoid (α := M)
  refine ⟨fun h ↦ (min_self c).ge.trans ((h c).trans (sum_le_sum fun _ _ ↦ min_le_right _ _)),
    fun h k ↦ ?_⟩
  by_cases hk : ∃ l ∈ t, k ≤ g l
  · obtain ⟨l, hl, hkl⟩ := hk
    exact (min_le_left _ _).trans ((min_eq_left hkl).ge.trans
      (single_le_sum (f := fun l ↦ min k (g l)) (fun _ _ ↦ zero_le) hl))
  · push Not at hk
    rw [sum_congr rfl fun l hl ↦ min_eq_right (hk l hl).le]
    exact (min_le_right _ _).trans h

/-- Raising the truncation level of `∑ l, min k (c l)` by one adds the number of members of the
family `c` exceeding `k`, the length of the `k`-th column of its Young diagram. -/
theorem sum_min_add_one (u : Finset α) (c : α → ℕ) (k : ℕ) :
    ∑ l ∈ u, min (k + 1) (c l) = ∑ l ∈ u, min k (c l) + #{l ∈ u | k < c l} := by
  rw [card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by split_ifs <;> omega

/-- Removing one box from each row `l` with `p l` of the Young diagram with rows `c l`, all of
them nonempty, removes `#{l ∈ u | p l}` boxes. -/
theorem sum_eq_sum_ite_add_card_filter (u : Finset α) (c : α → ℕ) (p : α → Prop) [DecidablePred p]
    (hp : ∀ l ∈ u, p l → 0 < c l) :
    ∑ l ∈ u, c l = ∑ l ∈ u, (if p l then c l - 1 else c l) + #{l ∈ u | p l} := by
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  by_cases h : p l
  · have := hp l hl h
    simp only [h, ↓reduceIte]
    omega
  · simp [h]

/-- Removing one box from each row `l` with `p l` of the Young diagram with rows `c l`, all of
them nonempty, removes `#{l ∈ u | p l}` boxes from its first `k + 1` columns when every other row
has length at most `k`; the remaining boxes of those columns lie in the first `k` columns. -/
theorem sum_min_add_one_eq_sum_min_ite_add_card_filter (u : Finset α) (c : α → ℕ)
    (p : α → Prop) [DecidablePred p] {k : ℕ} (hp : ∀ l ∈ u, p l → 0 < c l)
    (hk : ∀ l ∈ u, ¬p l → c l ≤ k) :
    ∑ l ∈ u, min (k + 1) (c l) =
      ∑ l ∈ u, min k (if p l then c l - 1 else c l) + #{l ∈ u | p l} := by
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  by_cases h : p l
  · have := hp l hl h
    simp only [h, ↓reduceIte]
    omega
  · have := hk l hl h
    simp only [h, ↓reduceIte]
    omega

/-- The truncated sum `∑ l, min k (c l)` is the number of boxes in the first `k` columns of the
Young diagram with rows `c l`, the sum of the column lengths `#{l ∈ u | i < c l}` for `i < k`. -/
theorem sum_min_eq_sum_range_card_filter_lt (u : Finset α) (c : α → ℕ) (k : ℕ) :
    ∑ l ∈ u, min k (c l) = ∑ i ∈ range k, #{l ∈ u | i < c l} := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_min_add_one, ih, sum_range_succ]

/-- Zero members of a family `c` contribute nothing to its truncated sums: summing `min k` over
the multiset of nonzero values of `c` on `s` gives `∑ l ∈ s, min k (c l)`. -/
theorem sum_map_min_filter_ne_zero (s : Finset α) (c : α → ℕ) (k : ℕ) :
    (((s.val.map c).filter (· ≠ 0)).map (min k)).sum = ∑ l ∈ s, min k (c l) := by
  classical
  rw [Multiset.filter_map, Multiset.map_map, ← Finset.filter_val, ← Finset.sum_eq_multiset_sum]
  refine sum_filter_of_ne fun l _ h ↦ ?_
  simp only [Function.comp_apply] at h ⊢
  rintro hl
  simp [hl] at h

/-- For `p < q`, the second differences of the truncated sums `∑ l, min k (c l)` at `p` and `q`
count the members of the family `c` strictly between `p` and `q`. -/
theorem sum_min_add_sum_min_eq (u : Finset α) (c : α → ℕ) {p q : ℕ} (hpq : p < q) :
    ∑ l ∈ u, min (p + 1) (c l) + ∑ l ∈ u, min (q - 1) (c l) =
      ∑ l ∈ u, min p (c l) + ∑ l ∈ u, min q (c l) + #{l ∈ u | p < c l ∧ c l < q} := by
  rw [card_filter, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by split_ifs <;> omega

/-- A pair of rows realising a strict inequality of column counts. Let `a` and `b` be finite
families of natural numbers, the sum of `a` being at most the sum of `b`, such that for some `k`
the column count
`∑ min k (b l)` of `b` is strictly smaller than the column count `∑ min k (a l)` of `a`.
Then `a` has two distinct members `a j ≤ a i` such that the inequality is strict for every `k`
with `a j ≤ k ≤ a i`. Moving one box from row `j` to row `i` lowers the column count of `a`
by one exactly for `a j ≤ k ≤ a i`. -/
theorem exists_ne_forall_sum_min_lt {s : Finset ι} {t : Finset κ} {a : ι → ℕ} {b : κ → ℕ}
    (hsum : ∑ l ∈ s, a l ≤ ∑ l ∈ t, b l)
    (hlt : ∃ k, ∑ l ∈ t, min k (b l) < ∑ l ∈ s, min k (a l)) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ a j ≤ a i ∧
      ∀ k, a j ≤ k → k ≤ a i → ∑ l ∈ t, min k (b l) < ∑ l ∈ s, min k (a l) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hlt
  -- From the largest member of either family on, the column counts are the sums.
  have hbig : ∀ k, s.sup a ⊔ t.sup b ≤ k →
      ∑ l ∈ s, min k (a l) ≤ ∑ l ∈ t, min k (b l) := by
    intro k hk
    rw [sum_congr rfl fun l hl => min_eq_right ((le_sup hl).trans (le_sup_left.trans hk)),
      sum_congr rfl fun l hl => min_eq_right ((le_sup hl).trans (le_sup_right.trans hk))]
    exact hsum
  -- `p < k₀ < q` are the nearest arguments around `k₀` where the column count of `a` is at most
  -- that of `b`.
  have hex : ∃ k, k₀ ≤ k ∧ ∑ l ∈ s, min k (a l) ≤ ∑ l ∈ t, min k (b l) :=
    ⟨max k₀ (s.sup a ⊔ t.sup b), le_max_left _ _, hbig _ (le_max_right _ _)⟩
  let p := Nat.findGreatest (fun k => ∑ l ∈ s, min k (a l) ≤ ∑ l ∈ t, min k (b l)) k₀
  let q := Nat.find hex
  have hp : ∑ l ∈ s, min p (a l) ≤ ∑ l ∈ t, min p (b l) :=
    Nat.findGreatest_spec (P := fun k => ∑ l ∈ s, min k (a l) ≤ ∑ l ∈ t, min k (b l))
      (Nat.zero_le k₀) (by simp)
  have hq : ∑ l ∈ s, min q (a l) ≤ ∑ l ∈ t, min q (b l) := (Nat.find_spec hex).2
  have hpk₀ : p < k₀ := lt_of_le_of_ne (Nat.findGreatest_le k₀) fun h => by
    rw [h] at hp
    exact hk₀.not_ge hp
  have hk₀q : k₀ < q := lt_of_le_of_ne (Nat.find_spec hex).1 fun h => by
    rw [← h] at hq
    exact hk₀.not_ge hq
  -- Strictly between `p` and `q` the inequality is strict.
  have hrun : ∀ k, p < k → k < q → ∑ l ∈ t, min k (b l) < ∑ l ∈ s, min k (a l) := by
    intro k hpk hkq
    by_contra! hge
    rcases le_total k k₀ with hk | hk
    · exact Nat.findGreatest_is_greatest hpk hk hge
    · exact Nat.find_min hex hkq ⟨hk, hge⟩
  -- Comparing second differences at `p` and `q` gives two members of `a` strictly between them.
  have h₁ := hrun (p + 1) (Nat.lt_succ_self p) (by omega)
  have h₂ := hrun (q - 1) (by omega) (by omega)
  have hs := sum_min_add_sum_min_eq s a (hpk₀.trans hk₀q)
  have ht := sum_min_add_sum_min_eq t b (hpk₀.trans hk₀q)
  have htwo : 1 < #{l ∈ s | p < a l ∧ a l < q} := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp htwo
  rw [mem_filter] at hx hy
  have hint (i j : ι) (hi : p < a i ∧ a i < q) (hj : p < a j ∧ a j < q) :
      ∀ k, a j ≤ k → k ≤ a i → ∑ l ∈ t, min k (b l) < ∑ l ∈ s, min k (a l) :=
    fun k hjk hki => hrun k (by omega) (by omega)
  rcases le_total (a y) (a x) with hyx | hxy'
  · exact ⟨x, hx.1, y, hy.1, hxy, hyx, hint x y hx.2 hy.2⟩
  · exact ⟨y, hy.1, x, hx.1, hxy.symm, hxy', hint y x hy.2 hx.2⟩

private theorem two_mul_sum_range_min_int_eq_of_le_right {S k : ℕ} (hSk : S ≤ k) :
    2 * ∑ s ∈ range S, ((min k s : ℕ) : ℤ) = (S : ℤ) ^ 2 - S := by
  have h : ∑ s ∈ range S, ((min k s : ℕ) : ℤ) = ∑ s ∈ range S, (s : ℤ) :=
    sum_congr rfl fun s hs ↦ by rw [min_eq_right ((mem_range.mp hs).le.trans hSk)]
  rw [h, mul_comm, Finset.sum_range_natCast_mul_two]
  ring

private theorem two_mul_sum_range_min_int_eq_of_le {S k : ℕ} (hkS : k ≤ S) :
    2 * ∑ s ∈ range S, ((min k s : ℕ) : ℤ) = 2 * (S : ℤ) * k - (k : ℤ) ^ 2 - k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkS
  rw [sum_range_add, mul_add, two_mul_sum_range_min_int_eq_of_le_right le_rfl]
  have htail : ∑ s ∈ range m, ((min k (k + s) : ℕ) : ℤ) = (m : ℤ) * k := by
    simp
  rw [htail]
  push_cast
  ring

private theorem intCast_two_mul_sum_range_min_sub_quad {R : Type*} [Ring R] (S k : ℕ) :
    ((2 * ∑ s ∈ range S, ((min k s : ℕ) : ℤ) - (2 * (S : ℤ) * k - (k : ℤ) ^ 2 - k) : ℤ) : R) =
      2 * ∑ s ∈ range S, ((min k s : ℕ) : R) - (2 * (S : R) * k - (k : R) ^ 2 - k) := by
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_natCast,
    Int.cast_ofNat]

/-- Exact formula for twice the truncated range sum `2 * ∑ s ∈ range S, min k s` when `k ≤ S`,
in any ring. -/
theorem two_mul_sum_range_min_eq_of_le {R : Type*} [Ring R] {S k : ℕ} (hkS : k ≤ S) :
    2 * ∑ s ∈ range S, ((min k s : ℕ) : R) = 2 * (S : R) * k - (k : R) ^ 2 - k := by
  have hZ := sub_eq_zero.mpr (two_mul_sum_range_min_int_eq_of_le hkS)
  have hR := congrArg (Int.cast (R := R)) hZ
  rw [intCast_two_mul_sum_range_min_sub_quad, Int.cast_zero] at hR
  exact sub_eq_zero.mp hR

/-- Exact formula for twice the truncated range sum `2 * ∑ s ∈ range S, min k s` for arbitrary
`k` and `S`, in any ring: with `m = min k S`, it equals `2 * S * m - m ^ 2 - m`. -/
theorem two_mul_sum_range_min_eq {R : Type*} [Ring R] (S k : ℕ) :
    2 * ∑ s ∈ range S, ((min k s : ℕ) : R) =
      2 * (S : R) * (min k S : ℕ) - ((min k S : ℕ) : R) ^ 2 - (min k S : ℕ) := by
  have hsum : ∑ s ∈ range S, ((min k s : ℕ) : R) =
      ∑ s ∈ range S, ((min (min k S) s : ℕ) : R) :=
    sum_congr rfl fun s hs ↦ by rw [min_assoc, min_eq_right (mem_range.mp hs).le]
  rw [hsum, two_mul_sum_range_min_eq_of_le (min_le_right k S)]

/-- Quadratic lower bound on the truncated range sum:
`2 * S * k - k ^ 2 - k ≤ 2 * ∑ s ∈ range S, min k s` in any ordered ring
(with equality whenever `k ≤ S`). -/
theorem le_two_mul_sum_range_min {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (S k : ℕ) :
    2 * (S : R) * k - (k : R) ^ 2 - k ≤ 2 * ∑ s ∈ range S, ((min k s : ℕ) : R) := by
  rcases le_or_gt k S with hkS | hSk
  · exact le_of_eq (two_mul_sum_range_min_eq_of_le hkS).symm
  have hZ : 0 ≤ 2 * ∑ s ∈ range S, ((min k s : ℕ) : ℤ) -
      (2 * (S : ℤ) * k - (k : ℤ) ^ 2 - k) := by
    rw [two_mul_sum_range_min_int_eq_of_le_right hSk.le]
    have hSkZ : (S : ℤ) ≤ k := by exact_mod_cast hSk.le
    nlinarith [sq_nonneg ((k : ℤ) - S), hSkZ]
  have hR : (0 : R) ≤
      ((2 * ∑ s ∈ range S, ((min k s : ℕ) : ℤ) -
        (2 * (S : ℤ) * k - (k : ℤ) ^ 2 - k) : ℤ) : R) := by
    simpa only [Int.cast_zero] using Int.cast_mono (R := R) hZ
  rw [intCast_two_mul_sum_range_min_sub_quad] at hR
  exact sub_nonneg.mp hR

/-- In a linearly ordered additive commutative group, the sum of `f` and `g` minus twice the sum of
their pointwise minima equals the `L¹` distance `∑ x ∈ s, |f x - g x|`. -/
theorem sum_add_sum_sub_two_nsmul_sum_min {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (s : Finset ι) (f g : ι → G) :
    ∑ x ∈ s, f x + ∑ x ∈ s, g x - 2 • ∑ x ∈ s, min (f x) (g x) = ∑ x ∈ s, |f x - g x| := by
  rw [two_nsmul, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← min_add_max (f x) (g x), add_sub_add_left_eq_sub, max_sub_min_eq_abs']

/-- For two functions on `s` with the same sum `S` in a linearly ordered field,
`S - ∑ x ∈ s, min (f x) (g x)` is half the `L¹` distance `∑ x ∈ s, |f x - g x|`. -/
theorem sub_sum_min_eq_sum_abs_div_two {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {s : Finset ι} {f g : ι → 𝕜} {S : 𝕜}
    (hf : ∑ x ∈ s, f x = S) (hg : ∑ x ∈ s, g x = S) :
    S - ∑ x ∈ s, min (f x) (g x) = (∑ x ∈ s, |f x - g x|) / 2 := by
  have h := sum_add_sum_sub_two_nsmul_sum_min s f g
  rw [hf, hg, two_nsmul] at h
  linarith

end Finset

namespace Multiset

/-- Raising the truncation level of `∑ x ∈ s, min k x` by one adds the number of elements of the
multiset `s` exceeding `k`; the multiset form of `Finset.sum_min_add_one`. -/
theorem sum_map_min_add_one (s : Multiset ℕ) (k : ℕ) :
    (s.map (min (k + 1))).sum = (s.map (min k)).sum + s.countP (k < ·) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [map_cons, sum_cons, countP_cons, ih]
    split_ifs <;> omega

end Multiset

namespace Fintype

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Truncated sums determine a family of positive naturals up to reindexing.** If two finite
families `e` and `e'` of positive natural numbers have the same truncated sums
`∑ min k (e i) = ∑ min k (e' j)` for every `k`, then they agree after a bijection of their index
types. Positivity is needed: members equal to `0` contribute nothing to any truncated sum. -/
theorem exists_equiv_of_forall_sum_min_eq {e : ι → ℕ} {e' : κ → ℕ} (he : ∀ i, 0 < e i)
    (he' : ∀ j, 0 < e' j) (h : ∀ k, ∑ i, min k (e i) = ∑ j, min k (e' j)) :
    ∃ σ : ι ≃ κ, ∀ i, e i = e' (σ i) := by
  classical
  have hcard (k : ℕ) : Fintype.card {i // e i = k} = Fintype.card {j // e' j = k} := by
    cases k with
    | zero =>
      have : IsEmpty {i // e i = 0} := ⟨fun i ↦ (he i.val).ne' i.property⟩
      have : IsEmpty {j // e' j = 0} := ⟨fun j ↦ (he' j.val).ne' j.property⟩
      simp
    | succ k =>
      -- The multiplicity of `k + 1` is a second difference of `k ↦ ∑ i, min k (e i)`.
      have hk (n : ℕ) : k < n ∧ n < k + 1 + 1 ↔ n = k + 1 := by omega
      have h₁ := Finset.sum_min_add_sum_min_eq Finset.univ e (by omega : k < k + 1 + 1)
      have h₂ := Finset.sum_min_add_sum_min_eq Finset.univ e' (by omega : k < k + 1 + 1)
      simp only [hk, Nat.add_sub_cancel] at h₁ h₂
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have := h k
      have := h (k + 1)
      have := h (k + 1 + 1)
      omega
  exact ⟨.ofFiberEquiv fun k ↦ Fintype.equivOfCardEq (hcard k),
    fun i ↦ (Equiv.ofFiberEquiv_map _ i).symm⟩

end Fintype
