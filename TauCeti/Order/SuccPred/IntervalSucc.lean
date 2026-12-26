/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Partitions of a linear order by a monotone two-sided sequence

Mathlib's `iUnion_Ico_map_succ_eq_Ici` covers `[f ⊥, ∞)` by the intervals `[f i, f (succ i))` of a
sequence `f` that is unbounded above. This file has the two-sided version: if `f` is monotone and
unbounded in both directions, these intervals cover the whole order. The case `f : ℤ → ℝ` cuts the
line at a bi-infinite sequence of times.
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
