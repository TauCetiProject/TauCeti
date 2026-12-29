/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.RunningInf

/-!
# Examples: the running infimum of a continuous path

The running infimum of the linear interpolation of the sequence `0, 1, -1` differs from the linear
interpolation of its running minima `0, 0, -1`.
-/

public section

open TauCeti unitInterval

namespace TauCeti.Examples.RunningInf

/-- The interpolation of `0, 1, -1` is nonnegative up to the time `3 / 4`, so its running infimum is
still `0` there, whereas the interpolation of the running minima `0, 0, -1` is `-1 / 2`. -/
example {f : ℕ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = -1) {t : I} (ht : (t : ℝ) = 3 / 4) :
    (interpolate 2 f).runningInf t = 0 ∧
      interpolate 2 (fun k ↦ (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one f) t =
        -1 / 2 := by
  constructor
  · refine le_antisymm ((ContinuousMap.runningInf_le _ nonneg').trans_eq
      ((interpolate_apply_zero 2 f).trans h0)) (ContinuousMap.le_runningInf_iff.2 fun s hs ↦ ?_)
    have hs' : (s : ℝ) ≤ 3 / 4 := ht ▸ hs
    rcases le_total (2 * (s : ℝ)) 1 with h | h
    · rw [interpolate_apply_of_mem_Icc (k := 0) f ⟨by simpa using nonneg s, by simpa using h⟩]
      simp [h0, h1, nonneg s]
    · rw [interpolate_apply_of_mem_Icc (k := 1) f ⟨by simpa using h, by push_cast; linarith⟩]
      norm_num [h1, h2]
      linarith
  · rw [interpolate_apply_of_mem_Icc (k := 1) _ (by norm_num [ht])]
    norm_num [ht, Finset.range_add_one, h0, h1, h2]

end TauCeti.Examples.RunningInf
