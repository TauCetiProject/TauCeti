/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Order.Preorder.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Ranks of the entries of a finite tuple

The rank of the entry `x i` of a tuple `x : ι → α` in a preorder is the number of entries
at most `x i`, `rank x i = #{j | x j ≤ x i}`. For an entry `x i` that occurs only once in a tuple
`x : Fin n → α` in a linear order it is the one-based position of `x i` in the sorted tuple,
`rank x i = ((Tuple.sort x).symm i : ℕ) + 1`. With ties every tied entry gets the largest of the
tied positions: the ranks of `(0.3, 0.3)` are `(2, 2)`. The absolute rank `absRank x i` is the
rank of `|x i|` among the absolute values of the entries. The strict rank
`strictRank x i = #{j | x j < x i}` (`TauCeti.strictRank`, from `TauCeti.Order.Preorder.Finite`)
counts the entries strictly below `x i`; for an entry that occurs only once in a tuple in a
partial order it is `rank x i - 1`.

For entries in a linear order, ranks only see the relative order of the entries, so they are
invariant under strictly increasing maps. In any preorder they are equivariant under relabelling
of the coordinates.

## Main definitions

* `TauCeti.rank` — the rank `#{j | x j ≤ x i}` of an entry of a finite tuple;
* `TauCeti.absRank` — the rank of `|x i|` among the absolute values of the entries.

## Main results

* `TauCeti.rank_le_rank_iff`, `TauCeti.rank_lt_rank_iff`, `TauCeti.rank_eq_rank_iff` — in a
  linear order, ranks order the entries as the entries themselves are ordered;
* `TauCeti.rank_comp_of_strictMono`, `TauCeti.rank_comp_equiv` — invariance under strictly
  increasing maps of entries in a linear order, and equivariance under relabelling in any
  preorder;
* `TauCeti.rank_eq_strictRank_add_one` — for an entry that occurs only once in a tuple in a
  partial order, `rank x i = strictRank x i + 1`;
* `TauCeti.rank_append_natAdd` — the rank of an entry of the second of two concatenated tuples;
* `TauCeti.sum_comp_rank_of_injective` — the ranks of distinct entries run through
  `1, …, card ι`;
* `TauCeti.rank_eq_sort_symm_add_one` — for an entry `x i` that occurs only once in a tuple
  `x : Fin n → α`, `rank x i = ((Tuple.sort x).symm i : ℕ) + 1`;
* `TauCeti.forall_rank_eq_iff_sort_eq_symm` — for distinct entries, the ranks are `σ + 1`
  exactly when `Tuple.sort x = σ.symm`;
* `TauCeti.absRank_le_absRank_iff`, `TauCeti.absRank_lt_absRank_iff`,
  `TauCeti.absRank_eq_absRank_iff` — absolute ranks order the entries as their absolute values are
  ordered;
* `TauCeti.absRank_pos`, `TauCeti.absRank_le_card`, `TauCeti.absRank_comp_equiv` — the bounds
  and the relabelling rule for absolute ranks;
* `TauCeti.measurable_rank`, `TauCeti.measurable_ranks`, `TauCeti.measurable_absRank`,
  `TauCeti.measurable_absRanks` — measurability of each rank and of the rank vector;
* `TauCeti.strictRank_le_strictRank_iff`, `TauCeti.strictRank_lt_strictRank_iff`,
  `TauCeti.strictRank_eq_strictRank_iff`, `TauCeti.strictRank_comp_of_strictMono`,
  `TauCeti.strictRank_comp_equiv`, `TauCeti.measurable_strictRank`,
  `TauCeti.measurable_strictRanks` — the strict-rank counterparts of the rank results;
* `TauCeti.le_card_strictRank_lt`, `TauCeti.card_strictRank_lt_of_injective` — at least `k`
  entries of a tuple with at least `k` entries have strict rank below `k`, and exactly `k` for
  distinct entries in a linear order.

The strict-rank counting results follow `le_card_conformalRank_lt` and
`card_conformalRank_lt_of_injective` in `CKSD/Learning/Generalization/Conformal.lean` of the
lean-CKSD project, https://github.com/bjbraams/lean-CKSD.
-/

public section

open Finset Function

namespace TauCeti

section strictRank

variable {ι α : Type*} [Fintype ι]

section Preorder

variable [Preorder α] [DecidableLT α]

/-- Strict ranks are equivariant under relabelling of the coordinates. -/
@[simp]
theorem strictRank_comp_equiv {κ : Type*} [Fintype κ] (x : ι → α) (e : κ ≃ ι) (k : κ) :
    strictRank (x ∘ e) k = strictRank x (e k) := by
  simp only [strictRank_def, comp_apply]
  exact card_equiv e fun j ↦ by simp

/-- At least `k` entries of a tuple with at least `k` entries have strict rank below `k`,
whatever the ties. -/
theorem le_card_strictRank_lt (x : ι → α) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    k ≤ #{i | strictRank x i < k} := by
  classical
  by_contra! hlt
  set s : Finset ι := {i | strictRank x i < k}
  have hne : (univ \ s).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty_iff_subset]
    exact fun h ↦ (card_le_card h).not_gt (hlt.trans_le (hk.trans_eq card_univ.symm))
  -- An entry outside `s` of least strict rank has every entry strictly below it in `s`.
  obtain ⟨i, hi, hmin⟩ := (univ \ s).exists_min_image (strictRank x) hne
  have hsub : ({j | x j < x i} : Finset ι) ⊆ s := fun j hj ↦ by
    by_contra hjs
    exact (hmin j (by simpa using hjs)).not_gt
      (strictRank_lt_strictRank_of_lt (by simpa using hj))
  exact (mem_sdiff.1 hi).2 <| (mem_filter_univ _).2 <|
    (strictRank_def x i).trans_lt ((card_le_card hsub).trans_lt hlt)

section Measurable

variable [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α]

/-- Each strict rank is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_strictRank (i : ι) : Measurable fun x : ι → α ↦ strictRank x i := by
  have hle (a b : ι) : MeasurableSet {x : ι → α | x a ≤ x b} :=
    OrderClosedTopology.isClosed_le'.measurableSet.preimage
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  simp only [strictRank_def, card_filter]
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
  -- The event `x j < x i` is the difference of the events `x j ≤ x i` and `x i ≤ x j`.
  convert (hle j i).diff (hle i j) using 1
  ext x
  simp [lt_iff_le_not_ge]

/-- The events `{strictRank x i < k}` are measurable. -/
theorem measurableSet_strictRank_lt (i : ι) (k : ℕ) :
    MeasurableSet {x : ι → α | strictRank x i < k} :=
  measurable_strictRank i measurableSet_Iio

/-- The number of coordinates of strict rank below `k` is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_card_strictRank_lt (k : ℕ) :
    Measurable fun x : ι → α ↦ #{i | strictRank x i < k} := by
  simp only [card_filter]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (measurableSet_strictRank_lt i k)
    measurable_const measurable_const

/-- The strict-rank vector is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_strictRanks : Measurable fun x : ι → α ↦ strictRank x :=
  Measurable.of_eval measurable_strictRank

end Measurable

end Preorder

section LinearOrder

variable [LinearOrder α]

/-- Strict ranks order the entries as the entries themselves are ordered. -/
@[simp]
theorem strictRank_le_strictRank_iff {x : ι → α} {i j : ι} :
    strictRank x i ≤ strictRank x j ↔ x i ≤ x j :=
  ⟨fun h ↦ not_lt.1 fun hji ↦ h.not_gt (strictRank_lt_strictRank_of_lt hji),
    strictRank_le_strictRank_of_le⟩

/-- Strict ranks strictly order the entries as the entries themselves are ordered. -/
@[simp]
theorem strictRank_lt_strictRank_iff {x : ι → α} {i j : ι} :
    strictRank x i < strictRank x j ↔ x i < x j := by
  simpa only [not_le] using strictRank_le_strictRank_iff.not

/-- Two entries have the same strict rank exactly when they are equal. -/
@[simp]
theorem strictRank_eq_strictRank_iff {x : ι → α} {i j : ι} :
    strictRank x i = strictRank x j ↔ x i = x j := by
  simp only [le_antisymm_iff, strictRank_le_strictRank_iff]

/-- Strict ranks of entries in a linear order are invariant under a strictly increasing map
applied to every entry. -/
theorem strictRank_comp_of_strictMono {β : Type*} [Preorder β] [DecidableLT β] {f : α → β}
    (hf : StrictMono f) (x : ι → α) : strictRank (f ∘ x) = strictRank x := by
  ext i
  simp only [strictRank_def, comp_apply, hf.lt_iff_lt]

/-- For distinct entries in a linear order and `k ≤ Fintype.card ι`, exactly `k` coordinates
have strict rank below `k`. -/
theorem card_strictRank_lt_of_injective {x : ι → α} (hx : Injective x) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : #{i | strictRank x i < k} = k := by
  classical
  let e := (Fintype.equivFin ι).symm
  let v := x ∘ e
  have hv : Injective v := hx.comp e.injective
  have hcard : #{i | strictRank v i < k} = #{i | strictRank x i < k} :=
    card_equiv e fun i ↦ by simp [v]
  rw [← hcard]
  -- The coordinates of strict rank below `k` are the images of the first `k` positions under
  -- the sorting permutation.
  have hsort : ({i | strictRank v i < k} : Finset (Fin (Fintype.card ι))) =
      ({r | (r : ℕ) < k} : Finset (Fin (Fintype.card ι))).map
        (Tuple.sort v).toEmbedding := by
    ext i
    simp [mem_map_equiv, strictRank_def, ← Tuple.val_sort_symm_apply fun _ h ↦ hv h]
  rw [hsort, card_map, Fin.card_filter_val_lt, min_eq_right hk]

end LinearOrder

end strictRank

section rank

variable {ι α : Type*} [Fintype ι]

section Preorder

variable [Preorder α] [DecidableLE α]

/-- The **rank** of the entry `x i` of a finite tuple: the number `#{j | x j ≤ x i}` of entries
at most `x i`. For distinct entries in a linear order it is the one-based position of `x i` in the
sorted tuple; tied entries all get the largest of their positions. -/
def rank (x : ι → α) (i : ι) : ℕ :=
  #{j | x j ≤ x i}

theorem rank_def (x : ι → α) (i : ι) : rank x i = #{j | x j ≤ x i} := (rfl)

/-- Every rank is positive, since `x i` is at most itself. -/
@[simp]
theorem rank_pos (x : ι → α) (i : ι) : 0 < rank x i :=
  card_pos.2 ⟨i, by simp⟩

/-- No rank exceeds the number of entries. -/
@[simp]
theorem rank_le_card (x : ι → α) (i : ι) : rank x i ≤ Fintype.card ι :=
  card_filter_le _ _

/-- If one entry is at most another, its rank is at most the rank of the other. -/
theorem rank_le_rank_of_le {x : ι → α} {i j : ι} (h : x i ≤ x j) : rank x i ≤ rank x j :=
  card_le_card (monotone_filter_right _ fun _ _ hk ↦ hk.trans h)

/-- A strictly larger entry has a strictly larger rank. -/
theorem rank_lt_rank_of_lt {x : ι → α} {i j : ι} (h : x i < x j) : rank x i < rank x j :=
  card_lt_card <| (ssubset_iff_of_subset (monotone_filter_right _ fun _ _ hk ↦ hk.trans h.le)).2
    ⟨j, by simp, by simpa using h.not_ge⟩

/-- Ranks are equivariant under relabelling of the coordinates. -/
@[simp]
theorem rank_comp_equiv {κ : Type*} [Fintype κ] (x : ι → α) (e : κ ≃ ι) (k : κ) :
    rank (x ∘ e) k = rank x (e k) := by
  simp only [rank_def, comp_apply]
  exact card_equiv e fun j ↦ by simp

/-- The rank of an entry `y j` in the concatenation of two tuples `x` and `y` is its rank in `y`
plus the number of entries of `x` at most `y j`. -/
theorem rank_append_natAdd {m n : ℕ} (x : Fin m → α) (y : Fin n → α) (j : Fin n) :
    rank (Fin.append x y) (Fin.natAdd m j) = #{i | x i ≤ y j} + rank y j := by
  simp only [rank_def, card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

section Measurable

variable [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α]

/-- Each rank is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_rank (i : ι) : Measurable fun x : ι → α ↦ rank x i := by
  simp only [rank_def, card_filter]
  -- The event `x j ≤ x i` is the preimage of the closed graph of `≤` under `(x j, x i)`.
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
    (OrderClosedTopology.isClosed_le'.measurableSet.preimage
      ((measurable_pi_apply j).prodMk (measurable_pi_apply i))) measurable_const measurable_const

/-- The rank vector is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_ranks : Measurable fun x : ι → α ↦ rank x :=
  Measurable.of_eval measurable_rank

end Measurable

end Preorder

section PartialOrder

variable [PartialOrder α] [DecidableLE α]

/-- The rank of an entry `x i` that occurs only once in the tuple is one more than its strict
rank, the number `#{j | x j < x i}` of entries below `x i`. -/
theorem rank_eq_strictRank_add_one [DecidableLT α] {x : ι → α} {i : ι}
    (hi : ∀ j, x j = x i → j = i) : rank x i = strictRank x i + 1 := by
  classical
  have h : filter (fun j ↦ x j ≤ x i) univ = insert i (filter (fun j ↦ x j < x i) univ) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq]
    exact ⟨fun h ↦ h.elim Or.inr fun h ↦ Or.inl (hi j h),
      fun h ↦ h.elim (fun h ↦ Or.inr (congrArg x h)) Or.inl⟩
  rw [rank_def, strictRank_def, h, card_insert_of_notMem (by simp)]

end PartialOrder

section LinearOrder

variable [LinearOrder α]

/-- Ranks order the entries as the entries themselves are ordered. -/
@[simp]
theorem rank_le_rank_iff {x : ι → α} {i j : ι} : rank x i ≤ rank x j ↔ x i ≤ x j :=
  ⟨fun h ↦ not_lt.1 fun hji ↦ h.not_gt (rank_lt_rank_of_lt hji), rank_le_rank_of_le⟩

/-- Ranks strictly order the entries as the entries themselves are ordered. -/
@[simp]
theorem rank_lt_rank_iff {x : ι → α} {i j : ι} : rank x i < rank x j ↔ x i < x j := by
  simpa only [not_le] using rank_le_rank_iff.not

/-- Two entries have the same rank exactly when they are equal. -/
@[simp]
theorem rank_eq_rank_iff {x : ι → α} {i j : ι} : rank x i = rank x j ↔ x i = x j := by
  simp only [le_antisymm_iff, rank_le_rank_iff]

/-- The ranks of a tuple with distinct entries run through `1, …, card ι`, so
`∑ᵢ g (rank x i) = ∑_{k < card ι} g (k + 1)` for every `g`. -/
theorem sum_comp_rank_of_injective {M : Type*} [AddCommMonoid M] {x : ι → α} (hx : Injective x)
    (g : ℕ → M) : ∑ i, g (rank x i) = ∑ k ∈ range (Fintype.card ι), g (k + 1) := by
  have hinj : Injective (rank x) := fun i j h ↦ hx (rank_eq_rank_iff.1 h)
  have himage : univ.image (rank x) = Ico 1 (Fintype.card ι + 1) := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun i _ ↦ ?_) ?_
    · exact mem_Ico.2 ⟨rank_pos x i, Nat.lt_succ_of_le (rank_le_card x i)⟩
    · rw [card_image_of_injective _ hinj, card_univ, Nat.card_Ico, Nat.add_sub_cancel]
  rw [← sum_image (f := g) hinj.injOn, himage, range_eq_Ico, sum_Ico_add' g]

/-- Ranks of entries in a linear order are invariant under a strictly increasing map applied to
every entry. -/
theorem rank_comp_of_strictMono {β : Type*} [Preorder β] [DecidableLE β] {f : α → β}
    (hf : StrictMono f) (x : ι → α) : rank (f ∘ x) = rank x := by
  ext i
  simp only [rank_def, comp_apply, hf.le_iff_le]

/-- For an entry `x i` that occurs only once in a tuple `x : Fin n → α`, for instance an entry of
an injective tuple, the rank of `x i` is one more than its position in the sorted tuple:
`rank x i = ((Tuple.sort x).symm i : ℕ) + 1`. -/
theorem rank_eq_sort_symm_add_one {n : ℕ} (x : Fin n → α) (i : Fin n)
    (hi : ∀ j, x j = x i → j = i) : rank x i = ((Tuple.sort x).symm i : ℕ) + 1 := by
  rw [rank_eq_strictRank_add_one hi, strictRank_def, Tuple.val_sort_symm_apply hi]

/-- For distinct entries, the ranks are the permutation `σ` shifted by one exactly when the
sorting permutation is `σ.symm`. -/
theorem forall_rank_eq_iff_sort_eq_symm {n : ℕ} {x : Fin n → α} (hx : Injective x)
    (σ : Equiv.Perm (Fin n)) :
    (∀ i, rank x i = (σ i : ℕ) + 1) ↔ Tuple.sort x = σ.symm := by
  simp only [fun i ↦ rank_eq_sort_symm_add_one x i fun _ h ↦ hx h, add_left_inj, Fin.val_inj]
  rw [← Equiv.ext_iff, eq_comm]
  exact ⟨fun h ↦ by rw [h, Equiv.symm_symm], fun h ↦ by rw [h, Equiv.symm_symm]⟩

end LinearOrder

end rank

section absRank

variable {ι α : Type*} [Fintype ι] [LinearOrder α] [AddGroup α]

/-- The **absolute rank** of the entry `x i` of a finite tuple: the rank of `|x i|` among the
absolute values `|x j|`, that is the number `#{j | |x j| ≤ |x i|}`. -/
def absRank (x : ι → α) (i : ι) : ℕ :=
  rank (fun j ↦ |x j|) i

theorem absRank_def (x : ι → α) (i : ι) : absRank x i = #{j | |x j| ≤ |x i|} := (rfl)

/-- The absolute ranks are the ranks of the absolute values. -/
theorem absRank_eq_rank (x : ι → α) : absRank x = rank fun j ↦ |x j| := (rfl)

/-- Absolute ranks only depend on the absolute values of the entries. -/
theorem absRank_congr {x y : ι → α} (h : ∀ j, |x j| = |y j|) : absRank x = absRank y := by
  rw [absRank_eq_rank, absRank_eq_rank, funext h]

/-- Absolute ranks are invariant under negation of the tuple. -/
@[simp]
theorem absRank_neg (x : ι → α) : absRank (-x) = absRank x :=
  absRank_congr fun j ↦ by simp

/-- Absolute ranks order the entries as their absolute values are ordered. -/
@[simp]
theorem absRank_le_absRank_iff {x : ι → α} {i j : ι} :
    absRank x i ≤ absRank x j ↔ |x i| ≤ |x j| :=
  rank_le_rank_iff

/-- Absolute ranks strictly order the entries as their absolute values are ordered. -/
@[simp]
theorem absRank_lt_absRank_iff {x : ι → α} {i j : ι} :
    absRank x i < absRank x j ↔ |x i| < |x j| :=
  rank_lt_rank_iff

/-- Two entries have the same absolute rank exactly when their absolute values are equal. -/
@[simp]
theorem absRank_eq_absRank_iff {x : ι → α} {i j : ι} :
    absRank x i = absRank x j ↔ |x i| = |x j| :=
  rank_eq_rank_iff

/-- Every absolute rank is positive. -/
@[simp]
theorem absRank_pos (x : ι → α) (i : ι) : 0 < absRank x i :=
  rank_pos _ i

/-- No absolute rank exceeds the number of entries. -/
@[simp]
theorem absRank_le_card (x : ι → α) (i : ι) : absRank x i ≤ Fintype.card ι :=
  rank_le_card _ i

/-- Absolute ranks are equivariant under relabelling of the coordinates. -/
@[simp]
theorem absRank_comp_equiv {κ : Type*} [Fintype κ] (x : ι → α) (e : κ ≃ ι) (k : κ) :
    absRank (x ∘ e) k = absRank x (e k) :=
  rank_comp_equiv (fun j ↦ |x j|) e k

variable [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableNeg α]

/-- Each absolute rank is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_absRank (i : ι) : Measurable fun x : ι → α ↦ absRank x i :=
  (measurable_rank i).comp <| Measurable.of_eval fun j ↦
    measurable_abs_of_measurableNeg.comp (measurable_pi_apply j)

/-- The vector of absolute ranks is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_absRanks : Measurable fun x : ι → α ↦ absRank x :=
  Measurable.of_eval measurable_absRank

end absRank

end TauCeti
