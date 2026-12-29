/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Data.Set.Lattice.Bounded

/-!
# Partitions of a linear order by a monotone sequence

Mathlib's `iUnion_Ico_map_succ_eq_Ici` covers `[f ⊥, ∞)` by the intervals `[f i, f (succ i))` of a
sequence `f` that is unbounded above. This file has two more versions for a monotone `f`:

* `Monotone.iUnion_Ico_map_succ_eq_univ`: if `f` is unbounded in both directions, these intervals
  cover the whole order. The case `f : ℤ → ℝ` cuts the line at a bi-infinite sequence of times.
* `Monotone.biUnion_Ico_Ico_map_succ`: the intervals with `m ≤ i < n` have union `[f m, f n)`.
  Mathlib's `Monotone.biUnion_Ico_Ioc_map_succ` is the version for `(f i, f (succ i)]`.
-/

public section

open Order Set

variable {α β : Type*} [LinearOrder α] [SuccOrder α] [IsSuccArchimedean α] [LinearOrder β]

/-- If `f` is monotone and its range is bounded neither below nor above, then the intervals
`[f i, f (succ i))` cover the whole order. -/
theorem Monotone.iUnion_Ico_map_succ_eq_univ {f : α → β} (hf : Monotone f)
    (hbelow : ¬BddBelow (range f)) (habove : ¬BddAbove (range f)) :
    ⋃ i, Ico (f i) (f (succ i)) = univ := by
  refine eq_univ_of_forall fun b ↦ ?_
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := not_bddBelow_iff.1 hbelow b
  have hab : ¬BddAbove (f '' Ici a) := fun ⟨B, hB⟩ ↦ habove ⟨B, forall_mem_range.2 fun i ↦
    (hf (le_max_left i a)).trans (hB (mem_image_of_mem f (le_max_right i a)))⟩
  have hb : b ∈ Ici (f a) := ha.le
  rw [← biUnion_Ici_Ico_map_succ (fun i hi ↦ hf hi) hab] at hb
  exact iUnion₂_subset_iUnion _ _ hb

/-- If `f` is monotone, then the union of the intervals `[f i, f (succ i))` over `m ≤ i < n` is
`[f m, f n)`. -/
theorem Monotone.biUnion_Ico_Ico_map_succ {f : α → β} (hf : Monotone f) (m n : α) :
    ⋃ i ∈ Ico m n, Ico (f i) (f (succ i)) = Ico (f m) (f n) := by
  rcases le_total n m with hnm | hmn
  · rw [Ico_eq_empty_of_le hnm, Ico_eq_empty_of_le (hf hnm), biUnion_empty]
  · refine Succ.rec (by simp) (fun k hmk ihk ↦ ?_) hmn
    rw [← Ico_union_Ico_eq_Ico (hf hmk) (hf (le_succ k)), union_comm, ← ihk]
    by_cases hk : IsMax k
    · rw [hk.succ_eq, Ico_self, empty_union]
    · rw [Ico_succ_right_eq_insert_of_not_isMax hmk hk, biUnion_insert]
