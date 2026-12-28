/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Semidiscrete

/-!
# Splitting semidiscrete last passage at a fixed time

At each intermediate time there is a line on which the composition inequality is sharp.
To find it, compare the time of the last jump of an optimal path with the prescribed time.
If the jump has already occurred, split on the final line. Otherwise split the shorter path
ending at the jump and append the final segment to its second part.
-/

public section

open Order Set

namespace TauCeti.LastPassage

/-- The last passage value is the maximum sum of the two passage values obtained by splitting
at time `y` on any intermediate line. The split may also be at either endpoint. -/
theorem isGreatest_semidiscreteValue_add_semidiscreteValue
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [PredOrder ι]
    {f : ι → ℝ → ℝ} {k l : ι} {x y z : ℝ}
    (hf : ∀ i ∈ Finset.Icc l k, ContinuousOn (f i) (Icc x z))
    (hxy : x ≤ y) (hyz : y ≤ z) (hlk : l ≤ k) :
    IsGreatest ((fun j ↦ semidiscreteValue f (x, k) (y, j) +
      semidiscreteValue f (y, j) (z, l)) '' Icc l k) (semidiscreteValue f (x, k) (z, l)) := by
  refine ⟨?_, forall_mem_image.2 fun j hj ↦
    semidiscreteValue_add_semidiscreteValue_le hf hxy hyz hj.1 hj.2⟩
  induction hlk using Pred.rec generalizing z with
  | rfl =>
    exact ⟨k, left_mem_Icc.2 le_rfl, by simp [hxy, hyz, hxy.trans hyz]⟩
  | pred l hl ih =>
    obtain ⟨w, hw, he⟩ := (isGreatest_semidiscreteValue_pred hf (hxy.trans hyz) hl).1
    have hpl := pred_le l
    have hpk := hpl.trans hl
    rcases le_total w y with hwy | hyw
    · refine ⟨pred l, left_mem_Icc.2 hpk, le_antisymm
        (semidiscreteValue_add_semidiscreteValue_le hf hxy hyz le_rfl hpk) ?_⟩
      have h := (isGreatest_semidiscreteValue_pred
        (fun i hi ↦ (hf i hi).mono (Icc_subset_Icc le_rfl hyz)) hxy hl).2
          (mem_image_of_mem _ (show w ∈ Icc x y from ⟨hw.1, hwy⟩))
      simp only [← he, semidiscreteValue_same_line f _ hyz]
      linarith
    · obtain ⟨j, hj, hjw⟩ := ih
        (fun i hi ↦ (hf i (Finset.Icc_subset_Icc hpl le_rfl hi)).mono
          (Icc_subset_Icc le_rfl hw.2)) hyw
      refine ⟨j, ⟨hpl.trans hj.1, hj.2⟩, le_antisymm
        (semidiscreteValue_add_semidiscreteValue_le hf hxy hyz (hpl.trans hj.1) hj.2) ?_⟩
      have h := (isGreatest_semidiscreteValue_pred
        (fun i hi ↦ (hf i (Finset.Icc_subset_Icc le_rfl hj.2 hi)).mono
          (Icc_subset_Icc hxy le_rfl)) hyz hj.1).2
            (mem_image_of_mem _ (show w ∈ Icc y z from ⟨hyw, hw.2⟩))
      simp only [← he, ← hjw, add_assoc]
      exact add_le_add_right h _

end TauCeti.LastPassage
