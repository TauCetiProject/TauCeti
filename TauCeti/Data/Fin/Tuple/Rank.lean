/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Ranks of the entries of a finite tuple

The rank of the entry `x i` of a tuple `x : ι → α` in a preorder is the number of entries
at most `x i`, `rank x i = #{j | x j ≤ x i}`. For an entry `x i` that occurs only once in a tuple
`x : Fin n → α` in a linear order it is the one-based position of `x i` in the sorted tuple,
`rank x i = ((Tuple.sort x).symm i : ℕ) + 1`. With ties every tied entry gets the largest of the
tied positions: the ranks of `(0.3, 0.3)` are `(2, 2)`. The absolute rank `absRank x i` is the
rank of `|x i|` among the absolute values of the entries.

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
* `TauCeti.rank_eq_card_lt_add_one` — for an entry that occurs only once in a tuple in a partial
  order, `rank x i = #{j | x j < x i} + 1`;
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
  `TauCeti.measurable_absRanks` — measurability of each rank and of the rank vector.
-/

public section

open Finset Function

namespace TauCeti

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

/-- The rank of an entry `x i` that occurs only once in the tuple is one more than the number of
entries below `x i`. -/
theorem rank_eq_card_lt_add_one [DecidableLT α] {x : ι → α} {i : ι}
    (hi : ∀ j, x j = x i → j = i) : rank x i = #{j | x j < x i} + 1 := by
  classical
  have h : filter (fun j ↦ x j ≤ x i) univ = insert i (filter (fun j ↦ x j < x i) univ) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq]
    exact ⟨fun h ↦ h.elim Or.inr fun h ↦ Or.inl (hi j h),
      fun h ↦ h.elim (fun h ↦ Or.inr (congrArg x h)) Or.inl⟩
  rw [rank_def, h, card_insert_of_notMem (by simp)]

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
  rw [rank_eq_card_lt_add_one hi, Tuple.val_sort_symm_apply hi]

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
