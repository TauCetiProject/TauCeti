/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Monotone.Monovary
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Monotone.MonovaryOrder
import TauCeti.Data.Finset.Max

/-!
# Largest subset sums

For a vector `a : ι → M` on a finite index type with values in a linearly ordered additive
commutative monoid, `TauCeti.maxSubsetSum i a` is the largest sum of `a` over a subset of `ι` of
size `i`, for `i : Fin (Fintype.card ι)`. It needs no order on the index type, and no
compatibility of the order with addition. When addition preserves the order
(`IsOrderedAddMonoid M`), it is monotone and subadditive in the vector, and on `Fin n` it is the
prefix sum of length `i` of the decreasing rearrangement `x ∘ Tuple.sortDesc x`. In an ordered
additive group it is the least value over the levels `c` of `∑ j, max (a j - c) 0 + i • c`, so
the convex functions `t ↦ max (t - c) 0` detect it.

## Main definitions

* `TauCeti.maxSubsetSum i a`: the largest sum of `i` coordinates of `a`.

## Main results

* `TauCeti.maxSubsetSum_le_iff`, `TauCeti.sum_le_maxSubsetSum`,
  `TauCeti.exists_sum_eq_maxSubsetSum`: `maxSubsetSum i a` is the maximum of the sums of `a`
  over the subsets of size `i`.
* `TauCeti.exists_card_eq_forall_sum_le`: a sum over a subset of given size is minimal on some
  subset.
* `TauCeti.maxSubsetSum_of_val_eq_zero`, `TauCeti.maxSubsetSum_of_val_eq_one`,
  `TauCeti.maxSubsetSum_const`, `TauCeti.maxSubsetSum_zero`: the values at sizes `0` and `1`, and
  on constant vectors.
* `TauCeti.maxSubsetSum_comp_equiv`, `TauCeti.maxSubsetSum_comp_perm`: invariance under
  reindexing.
* `Monotone.maxSubsetSum_comp`, `TauCeti.maxSubsetSum_smul`: `maxSubsetSum i` commutes with
  monotone additive maps, and is positively homogeneous.
* `TauCeti.le_of_sum_eq_maxSubsetSum`, `TauCeti.sum_eq_maxSubsetSum_of_forall_notMem_le`,
  `TauCeti.sum_eq_maxSubsetSum_iff`: in an ordered cancellative additive monoid, a set of size `i`
  attains `maxSubsetSum i a` exactly when it carries the largest coordinates of `a`; the converse
  direction only needs an ordered additive monoid.
* `TauCeti.maxSubsetSum_mono`, `TauCeti.maxSubsetSum_add_le`: in an ordered additive monoid,
  `maxSubsetSum i` is monotone and subadditive.
* `TauCeti.maxSubsetSum_add_const`: in an ordered additive monoid, adding `c` to every coordinate
  adds `i • c`.
* `TauCeti.nsmul_sum_le_card_nsmul_maxSubsetSum`: in an ordered additive monoid,
  `i • ∑ j, a j ≤ card ι • maxSubsetSum i a`.
* `TauCeti.sum_max_sub_eq_of_le`: at a level `c` below every summand, the stop-loss sum
  `∑ max (v i - c) 0` is the linear sum `∑ (v i - c)`.
* `TauCeti.maxSubsetSum_le_sum_max_sub_add`, `TauCeti.exists_sum_max_sub_add_eq_maxSubsetSum`: in
  an ordered additive group, `maxSubsetSum i a` is the least value of
  `∑ j, max (a j - c) 0 + i • c` over the levels `c`.
* `TauCeti.prefixSum_le_maxSubsetSum`, `TauCeti.prefixSum_add_apply_le_maxSubsetSum`: on
  `Fin n`, the sum of the first `j` coordinates, and the sum of the first `j - 1` coordinates and
  one later coordinate, are at most the largest sum of `j` coordinates.
* `Antitone.maxSubsetSum_eq_prefixSum`, `TauCeti.maxSubsetSum_eq_prefixSum_sortDesc`: in an
  ordered additive monoid, on `Fin n`, the largest sum of `i` coordinates is a prefix sum of the
  decreasing rearrangement.
* `Monovary.maxSubsetSum_add`: in an ordered additive monoid, `maxSubsetSum i` is additive on two
  vectors ordered the same way.

## References

The definition follows the shape of Mathlib pull request #41898. The comparison of subset sums
with the prefix sums of the decreasing rearrangement
(`TauCeti.maxSubsetSum_eq_prefixSum_sortDesc`, and `Antitone.sum_le_prefixSum` in
`TauCeti.Algebra.BigOperators.Finset.PartialSum`) is adapted from `sum_le_sumInitial_of_antitone`
and `sum_le_sumLargest` in `CKMA/Analysis/Convex/Majorization.lean` of the lean-CKMA project.
-/

public section

open Finset

namespace TauCeti

variable {ι κ M : Type*} [Fintype ι] [Fintype κ]

section MaxSubsetSum

variable [AddCommMonoid M] [LinearOrder M] {i : Fin (Fintype.card ι)} {a b : ι → M}

/-- The largest sum of `i` coordinates of `a`, the maximum of `∑ j ∈ s, a j` over the subsets
`s` of size `i`. -/
def maxSubsetSum (i : Fin (Fintype.card ι)) (a : ι → M) : M :=
  (univ.powersetCard i).sup' (powersetCard_nonempty.mpr (by rw [card_univ]; exact i.isLt.le))
    fun s ↦ ∑ j ∈ s, a j

/-- The defining formula of `maxSubsetSum` as a maximum over `Finset.powersetCard`. -/
theorem maxSubsetSum_def (i : Fin (Fintype.card ι)) (a : ι → M) :
    maxSubsetSum i a =
      (univ.powersetCard i).sup' (powersetCard_nonempty.mpr (by rw [card_univ]; exact i.isLt.le))
        fun s ↦ ∑ j ∈ s, a j := by
  rw [maxSubsetSum]

/-- `maxSubsetSum i a` is at most `c` exactly when every sum of `i` coordinates of `a` is. -/
theorem maxSubsetSum_le_iff {c : M} :
    maxSubsetSum i a ≤ c ↔ ∀ s : Finset ι, #s = i → ∑ j ∈ s, a j ≤ c := by
  simp [maxSubsetSum_def, Finset.sup'_le_iff, mem_powersetCard]

/-- `c` is at most `maxSubsetSum i a` exactly when `c` is at most some sum of `i` coordinates
of `a`. -/
theorem le_maxSubsetSum_iff {c : M} :
    c ≤ maxSubsetSum i a ↔ ∃ s : Finset ι, #s = i ∧ c ≤ ∑ j ∈ s, a j := by
  simp [maxSubsetSum_def, Finset.le_sup'_iff, mem_powersetCard]

/-- Every sum of `i` coordinates of `a` is at most `maxSubsetSum i a`. -/
theorem sum_le_maxSubsetSum {s : Finset ι} (hs : #s = i) : ∑ j ∈ s, a j ≤ maxSubsetSum i a :=
  le_maxSubsetSum_iff.mpr ⟨s, hs, le_rfl⟩

/-- `maxSubsetSum i a` is attained by a subset of size `i`. -/
theorem exists_sum_eq_maxSubsetSum (i : Fin (Fintype.card ι)) (a : ι → M) :
    ∃ s : Finset ι, #s = i ∧ ∑ j ∈ s, a j = maxSubsetSum i a := by
  obtain ⟨s, hs, h⟩ := exists_mem_eq_sup' (s := univ.powersetCard i)
    (powersetCard_nonempty.mpr (by rw [card_univ]; exact i.isLt.le)) fun s ↦ ∑ j ∈ s, a j
  exact ⟨s, (mem_powersetCard.mp hs).2, by rw [maxSubsetSum_def, h]⟩

/-- Among the finsets of the size of `s` there is one on which the sum of `y` is minimal. -/
theorem exists_card_eq_forall_sum_le {ι : Type*} [Finite ι] (y : ι → M) (s : Finset ι) :
    ∃ t : Finset ι, #t = #s ∧ ∀ t' : Finset ι, #t' = #s → ∑ i ∈ t, y i ≤ ∑ i ∈ t', y i := by
  have := Fintype.ofFinite ι
  simpa using exists_min_image (powersetCard #s univ) (fun t ↦ ∑ i ∈ t, y i) ⟨s, by simp⟩

/-- The largest sum of no coordinates is `0`. -/
@[simp]
theorem maxSubsetSum_of_val_eq_zero (hi : (i : ℕ) = 0) : maxSubsetSum i a = 0 := by
  obtain ⟨s, hs, h⟩ := exists_sum_eq_maxSubsetSum i a
  rw [← h, card_eq_zero.mp (hs.trans hi), sum_empty]

/-- The largest sum of one coordinate of `a` is its largest coordinate. -/
theorem maxSubsetSum_of_val_eq_one (hi : (i : ℕ) = 1) :
    maxSubsetSum i a = univ.sup' (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp i.pos)) a := by
  refine le_antisymm (maxSubsetSum_le_iff.mpr fun s hs ↦ ?_) ?_
  · obtain ⟨j, rfl⟩ := card_eq_one.mp (hs.trans hi)
    rw [sum_singleton]
    exact le_sup' a (mem_univ j)
  · obtain ⟨j, -, hj⟩ := exists_mem_eq_sup'
      (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp i.pos)) a
    simpa [hj] using sum_le_maxSubsetSum (a := a) (s := {j}) (by simp [hi])

/-- The largest sum of `i` coordinates of a constant vector `c` is `i • c`. -/
@[simp]
theorem maxSubsetSum_const (i : Fin (Fintype.card ι)) (c : M) :
    maxSubsetSum i (fun _ ↦ c) = (i : ℕ) • c := by
  obtain ⟨s, hs, h⟩ := exists_sum_eq_maxSubsetSum i fun _ ↦ c
  rw [← h, sum_const, hs]

/-- The largest sum of `i` coordinates of the zero vector is `0`. -/
@[simp]
theorem maxSubsetSum_zero (i : Fin (Fintype.card ι)) : maxSubsetSum i (0 : ι → M) = 0 :=
  (maxSubsetSum_const i 0).trans (nsmul_zero _)

/-- Largest subset sums are invariant under reindexing along an equivalence `e : κ ≃ ι`; the
size `i` is transported along `Fintype.card κ = Fintype.card ι`. -/
theorem maxSubsetSum_comp_equiv (e : κ ≃ ι) (i : Fin (Fintype.card ι)) (a : ι → M) :
    maxSubsetSum (Fin.cast (Fintype.card_congr e).symm i) (a ∘ e) = maxSubsetSum i a := by
  simp only [maxSubsetSum_def, Fin.val_cast]
  conv_rhs => simp only [← map_univ_equiv e, powersetCard_map]
  rw [sup'_map]
  simp [Function.comp_def, sum_map]

/-- Largest subset sums are invariant under permuting the coordinates. -/
@[simp]
theorem maxSubsetSum_comp_perm (σ : Equiv.Perm ι) (i : Fin (Fintype.card ι)) (a : ι → M) :
    maxSubsetSum i (a ∘ σ) = maxSubsetSum i a := by
  simpa using maxSubsetSum_comp_equiv σ i a

/-- `maxSubsetSum i` commutes with monotone additive maps. -/
theorem _root_.Monotone.maxSubsetSum_comp {N : Type*} [AddCommMonoid N] [LinearOrder N]
    {f : M →+ N} (hf : Monotone f) (i : Fin (Fintype.card ι)) (a : ι → M) :
    maxSubsetSum i (f ∘ a) = f (maxSubsetSum i a) := by
  simp only [maxSubsetSum_def, Function.comp_apply, ← map_sum]
  exact (apply_sup'_eq_sup'_comp _ f fun _ _ ↦ hf.map_max).symm

/-- `maxSubsetSum i` is positively homogeneous. -/
theorem maxSubsetSum_smul {R : Type*} [Zero R] [Preorder R] [DistribSMul R M] [PosSMulMono R M]
    {c : R} (hc : 0 ≤ c) (i : Fin (Fintype.card ι)) (a : ι → M) :
    maxSubsetSum i (c • a) = c • maxSubsetSum i a := by
  have hf : Monotone (DistribSMul.toAddMonoidHom M c) := fun _ _ h ↦ by
    simpa using smul_le_smul_of_nonneg_left h hc
  have h : c • a = DistribSMul.toAddMonoidHom M c ∘ a := by ext; simp
  rw [h, hf.maxSubsetSum_comp, DistribSMul.toAddMonoidHom_apply]

/-- A set of indices attaining the largest sum of `i` coordinates of `a` contains the largest
coordinates: every coordinate outside it is at most every coordinate inside it. -/
theorem le_of_sum_eq_maxSubsetSum [IsOrderedCancelAddMonoid M] {T : Finset ι} (hT : #T = i)
    (hTsum : ∑ j ∈ T, a j = maxSubsetSum i a) {j k : ι} (hj : j ∉ T) (hk : k ∈ T) :
    a j ≤ a k := by
  classical
  -- Otherwise exchanging `k` for `j` would increase the sum.
  have h := sum_le_maxSubsetSum (a := a) (s := insert j (T.erase k)) (i := i) (by
    rw [card_insert_of_notMem (by simp [hj]), card_erase_add_one hk, hT])
  rwa [sum_insert (by simp [hj]), ← hTsum, ← add_sum_erase T a hk, add_le_add_iff_right] at h

/-- A set of `i` indices carrying the largest coordinates of `a`, in the sense that every
coordinate outside it is at most every coordinate inside it, attains `maxSubsetSum i a`. -/
theorem sum_eq_maxSubsetSum_of_forall_notMem_le [IsOrderedAddMonoid M] {T : Finset ι}
    (hT : #T = i) (hsep : ∀ j ∉ T, ∀ k ∈ T, a j ≤ a k) : ∑ j ∈ T, a j = maxSubsetSum i a := by
  classical
  refine le_antisymm (sum_le_maxSubsetSum hT) (maxSubsetSum_le_iff.mpr fun s hs ↦ ?_)
  -- Compare the parts of `s` and `T` outside their intersection: they have the same size, and
  -- every coordinate in `s \ T` is at most every coordinate in `T \ s`.
  have hcard : #(s \ T) = #(T \ s) := by
    have h1 := card_sdiff_add_card_inter s T
    have h2 := card_sdiff_add_card_inter T s
    rw [inter_comm] at h2
    omega
  rw [← sum_inter_add_sum_sdiff s T, ← sum_inter_add_sum_sdiff T s, inter_comm T s]
  refine add_le_add le_rfl ?_
  rcases (T \ s).eq_empty_or_nonempty with h | h
  · have h' : s \ T = ∅ := card_eq_zero.mp (by rw [hcard, h, card_empty])
    simp [h, h']
  calc ∑ j ∈ s \ T, a j ≤ #(s \ T) • (T \ s).inf' h a :=
        sum_le_card_nsmul _ a _ fun j hj ↦ le_inf' h a fun k hk ↦
          hsep j (mem_sdiff.mp hj).2 k (mem_sdiff.mp hk).1
    _ ≤ ∑ k ∈ T \ s, a k := hcard ▸ card_nsmul_le_sum _ a _ fun k hk ↦ inf'_le a hk

/-- In an ordered cancellative additive monoid, a set of `i` indices attains `maxSubsetSum i a`
exactly when every coordinate of `a` outside it is at most every coordinate inside it. -/
theorem sum_eq_maxSubsetSum_iff [IsOrderedCancelAddMonoid M] {T : Finset ι} (hT : #T = i) :
    ∑ j ∈ T, a j = maxSubsetSum i a ↔ ∀ j ∉ T, ∀ k ∈ T, a j ≤ a k :=
  ⟨fun h _ hj _ hk ↦ le_of_sum_eq_maxSubsetSum hT h hj hk,
    sum_eq_maxSubsetSum_of_forall_notMem_le hT⟩

variable [IsOrderedAddMonoid M]

/-- `maxSubsetSum i` is monotone in the vector. -/
theorem maxSubsetSum_mono (i : Fin (Fintype.card ι)) :
    Monotone (maxSubsetSum i : (ι → M) → M) := fun _ _ hxy ↦ by
  simp only [maxSubsetSum_def]
  exact sup'_mono_fun fun _ _ ↦ sum_le_sum fun j _ ↦ hxy j

/-- `maxSubsetSum i` is subadditive. -/
theorem maxSubsetSum_add_le (i : Fin (Fintype.card ι)) (a b : ι → M) :
    maxSubsetSum i (a + b) ≤ maxSubsetSum i a + maxSubsetSum i b :=
  maxSubsetSum_le_iff.mpr fun _ hs ↦ by
    simpa only [Pi.add_apply, sum_add_distrib] using
      add_le_add (sum_le_maxSubsetSum hs) (sum_le_maxSubsetSum hs)

/-- Adding a constant `c` to every coordinate adds `i • c` to the largest sum of `i` coordinates. -/
theorem maxSubsetSum_add_const (i : Fin (Fintype.card ι)) (a : ι → M) (c : M) :
    maxSubsetSum i (fun j ↦ a j + c) = maxSubsetSum i a + (i : ℕ) • c := by
  refine le_antisymm ((maxSubsetSum_add_le i a fun _ ↦ c).trans_eq (by rw [maxSubsetSum_const])) ?_
  obtain ⟨s, hs, h⟩ := exists_sum_eq_maxSubsetSum i a
  rw [← h, ← hs, ← sum_const, ← sum_add_distrib]
  exact sum_le_maxSubsetSum hs

/-- The largest sum of `i` coordinates is at least `i / card ι` times the total:
`i • ∑ j, a j ≤ card ι • maxSubsetSum i a`. -/
theorem nsmul_sum_le_card_nsmul_maxSubsetSum (i : Fin (Fintype.card ι)) (a : ι → M) :
    (i : ℕ) • ∑ j, a j ≤ Fintype.card ι • maxSubsetSum i a := by
  classical
  -- A set `T` of `i` indices carrying the largest coordinates of `a`.
  obtain ⟨T, -, hT, hsep⟩ := univ.exists_subset_card_eq_forall_le (β := Mᵒᵈ)
    (fun j ↦ OrderDual.toDual (a j)) (n := i) (by simp)
  refine le_trans ?_ (nsmul_le_nsmul_right (sum_le_maxSubsetSum hT) _)
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [← hT]
  -- Every coordinate in `T` is at least `m`, and every coordinate outside `T` at most `m`.
  set m := T.inf' hTne a
  have hin : (i : ℕ) • m ≤ ∑ k ∈ T, a k := hT ▸ card_nsmul_le_sum T a m fun k hk ↦ inf'_le a hk
  have hout : ∑ j ∈ Tᶜ, a j ≤ (Fintype.card ι - i) • m := by
    rw [← hT, ← card_compl]
    exact sum_le_card_nsmul Tᶜ a m fun j hj ↦
      le_inf' hTne a fun k hk ↦ hsep k hk j (mem_univ j) (mem_compl.mp hj)
  have hn : Fintype.card ι = (Fintype.card ι - i) + i := (Nat.sub_add_cancel i.isLt.le).symm
  calc (i : ℕ) • ∑ j, a j = (i : ℕ) • ∑ k ∈ T, a k + (i : ℕ) • ∑ j ∈ Tᶜ, a j := by
        rw [← sum_add_sum_compl T, nsmul_add]
    _ ≤ (i : ℕ) • ∑ k ∈ T, a k + (Fintype.card ι - i) • ((i : ℕ) • m) := by
        rw [smul_comm]
        exact add_le_add_right (nsmul_le_nsmul_right hout _) _
    _ ≤ (i : ℕ) • ∑ k ∈ T, a k + (Fintype.card ι - i) • ∑ k ∈ T, a k :=
        add_le_add_right (nsmul_le_nsmul_right hin _) _
    _ = Fintype.card ι • ∑ k ∈ T, a k := by
        rw [add_comm, ← add_nsmul, ← hn]

end MaxSubsetSum

/-! ### Largest subset sums through the stop-loss transform -/

section StopLoss

variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

/-- At a level `c` below every coordinate `v i` with `i ∈ s`, the stop-loss sum over `s` is
linear: `∑ i ∈ s, max (v i - c) 0 = ∑ i ∈ s, (v i - c)`. -/
theorem sum_max_sub_eq_of_le {α : Type*} {s : Finset α} {v : α → M} {c : M}
    (h : ∀ i ∈ s, c ≤ v i) : ∑ i ∈ s, max (v i - c) 0 = ∑ i ∈ s, (v i - c) :=
  sum_congr rfl fun i hi ↦ max_eq_left (sub_nonneg.2 (h i hi))

/-- At every level `c`, the largest sum of `i` coordinates of `a` is at most
`∑ j, max (a j - c) 0 + i • c`. -/
theorem maxSubsetSum_le_sum_max_sub_add (i : Fin (Fintype.card ι)) (a : ι → M) (c : M) :
    maxSubsetSum i a ≤ ∑ j, max (a j - c) 0 + (i : ℕ) • c := by
  refine maxSubsetSum_le_iff.mpr fun s hs ↦ ?_
  calc ∑ j ∈ s, a j = ∑ j ∈ s, (a j - c) + (i : ℕ) • c := by
        rw [sum_sub_distrib, sum_const, hs, sub_add_cancel]
    _ ≤ ∑ j ∈ s, max (a j - c) 0 + (i : ℕ) • c := by
        gcongr with j
        exact le_max_left _ _
    _ ≤ ∑ j, max (a j - c) 0 + (i : ℕ) • c := by
        gcongr
        exacts [fun j _ _ ↦ le_max_right _ _, subset_univ s]

/-- The bound `TauCeti.maxSubsetSum_le_sum_max_sub_add` is attained: at a level `c` separating
`i` largest coordinates of `a` from the others, `∑ j, max (a j - c) 0 + i • c` is the largest sum
of `i` coordinates of `a`. -/
theorem exists_sum_max_sub_add_eq_maxSubsetSum (i : Fin (Fintype.card ι)) (a : ι → M) :
    ∃ c, ∑ j, max (a j - c) 0 + (i : ℕ) • c = maxSubsetSum i a := by
  classical
  obtain ⟨T, hT, hTsum⟩ := exists_sum_eq_maxSubsetSum i a
  -- A level `c` separating the coordinates on `T` from those off `T`.
  obtain ⟨c, hcT, hcTc⟩ : ∃ c, (∀ j ∈ T, c ≤ a j) ∧ ∀ j ∉ T, a j ≤ c := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have : Nonempty ι := Fintype.card_pos_iff.mp (Fin.pos i)
      exact ⟨univ.sup' univ_nonempty a, by simp, fun j _ ↦ le_sup' a (mem_univ j)⟩
    · exact ⟨T.inf' hne a, fun j hj ↦ inf'_le a hj,
        fun j hj ↦ le_inf' hne a fun k hk ↦ le_of_sum_eq_maxSubsetSum hT hTsum hj hk⟩
  refine ⟨c, ?_⟩
  have hon : ∑ j ∈ T, max (a j - c) 0 = ∑ j ∈ T, (a j - c) :=
    sum_max_sub_eq_of_le hcT
  have hoff : ∑ j ∈ Tᶜ, max (a j - c) 0 = 0 :=
    sum_eq_zero fun j hj ↦ max_eq_right (sub_nonpos.2 (hcTc j (mem_compl.1 hj)))
  rw [← sum_add_sum_compl T, hon, hoff, add_zero, sum_sub_distrib, sum_const, hT, sub_add_cancel,
    hTsum]

end StopLoss

/-! ### Largest subset sums of tuples -/

section Tuple

variable {n : ℕ} [AddCommMonoid M] [LinearOrder M]

/-- The sum of the first `j` coordinates is at most the largest sum of `j` coordinates. -/
theorem prefixSum_le_maxSubsetSum (j : Fin (Fintype.card (Fin n))) (x : Fin n → M) :
    prefixSum j x ≤ maxSubsetSum j x := by
  rw [prefixSum_def]
  exact sum_le_maxSubsetSum (by
    rw [Fin.card_filter_val_lt, min_eq_right (by simpa using j.isLt.le)])

/-- The sum of the first `k` coordinates and a coordinate `i ≥ k` is at most the largest sum of
`k + 1` coordinates. -/
theorem prefixSum_add_apply_le_maxSubsetSum {k : ℕ} {i : Fin n} (hki : k ≤ i)
    {j : Fin (Fintype.card (Fin n))} (hj : (j : ℕ) = k + 1) (x : Fin n → M) :
    prefixSum k x + x i ≤ maxSubsetSum j x := by
  have hi : i ∉ univ.filter fun l : Fin n ↦ (l : ℕ) < k := by
    simp only [mem_filter, mem_univ, true_and, not_lt]
    exact hki
  have hkn : k ≤ n := hki.trans i.isLt.le
  rw [prefixSum_def, add_comm, ← sum_insert hi]
  exact sum_le_maxSubsetSum (by rw [card_insert_of_notMem hi, Fin.card_filter_val_lt,
    min_eq_right hkn, hj])

end Tuple

section Sorted

variable {n : ℕ} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]

/-- For an antitone tuple, the largest sum of `i` coordinates is the sum of the first `i`. -/
theorem _root_.Antitone.maxSubsetSum_eq_prefixSum {x : Fin n → M} (hx : Antitone x)
    (i : Fin (Fintype.card (Fin n))) : maxSubsetSum i x = prefixSum i x :=
  le_antisymm (maxSubsetSum_le_iff.mpr fun s hs ↦ hs ▸ hx.sum_le_prefixSum s)
    (prefixSum_le_maxSubsetSum i x)

/-- On `Fin n`, the largest sum of `i` coordinates of `x` is the sum of the first `i`
coordinates of its decreasing rearrangement. -/
theorem maxSubsetSum_eq_prefixSum_sortDesc (x : Fin n → M) (i : Fin (Fintype.card (Fin n))) :
    maxSubsetSum i x = prefixSum i (x ∘ Tuple.sortDesc x) := by
  rw [← (Tuple.antitone_sortDesc x).maxSubsetSum_eq_prefixSum, maxSubsetSum_comp_perm]

/-- For two vectors ordered the same way, the largest sum of `i` coordinates of their sum is the
sum of their largest sums of `i` coordinates: one set of `i` indices attains all three. -/
theorem _root_.Monovary.maxSubsetSum_add {a b : ι → M} (hab : Monovary a b)
    (i : Fin (Fintype.card ι)) :
    maxSubsetSum i (a + b) = maxSubsetSum i a + maxSubsetSum i b := by
  -- List `ι` so that both vectors decrease; the first `i` indices then attain all three.
  obtain ⟨_, ha, hb⟩ := hab.exists_antitone
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  have ha' : Antitone (a ∘ e.toEquiv) := ha.comp_monotone e.monotone
  have hb' : Antitone (b ∘ e.toEquiv) := hb.comp_monotone e.monotone
  have hab' : Antitone (a ∘ e.toEquiv + b ∘ e.toEquiv) := ha'.add hb'
  rw [← maxSubsetSum_comp_equiv e.toEquiv i a, ← maxSubsetSum_comp_equiv e.toEquiv i b,
    ← maxSubsetSum_comp_equiv e.toEquiv i (a + b), Pi.add_comp,
    hab'.maxSubsetSum_eq_prefixSum, ha'.maxSubsetSum_eq_prefixSum,
    hb'.maxSubsetSum_eq_prefixSum, prefixSum_add]

end Sorted

end TauCeti
