/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.SupremumTime
import TauCeti.Examples.Probability.Process.SkorokhodSpace.FirstPassage

/-!
# Checks: supremum times of explicit paths

* The path which rises with slope `1` until time `1`, jumps there to `0` and stays at `0` has
  supremum `1` over `[0, 2]`. It reaches it only as its left limit at time `1`: its supremum time at
  `2` is `1`, although its value there is `0`. This is why `TauCeti.Cadlag.isLeast_supTime` takes
  left limits into account.
* The path equal to `u ↦ -u (1 - u)` on `[0, 1)` and to `-1` from `1` on reaches its supremum `0` as
  its left limit at time `1`, but `1` is not in the closure of the set of its record times, which is
  `{0}`: the converse of `TauCeti.Cadlag.max_leftLim_eq_runningSup_of_mem_closure` fails.
-/

open Filter Function Set TauCeti.Cadlag
open TauCeti.Examples.CadlagFirstPassage (linearPath)
open scoped NNReal Topology

public noncomputable section

namespace TauCeti.Examples.CadlagSupremumTime

/-- The path which rises with slope `1` until time `1`, jumps there to `0` and stays at `0`. -/
def resetPath : Cadlag ℝ := concat 1 linearPath (const 0)

/-- The values of `resetPath`. -/
theorem resetPath_apply (t : ℝ≥0) : resetPath t = if t < 1 then (t : ℝ) else 0 := by
  simp [resetPath, concat_apply]

/-- The running supremum of `resetPath` is `min t 1`. -/
theorem runningSup_resetPath (t : ℝ≥0) : resetPath.runningSup t = min (t : ℝ) 1 := by
  refine le_antisymm (resetPath.runningSup_le_iff.2 fun s hs ↦ ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rw [resetPath_apply]
    split_ifs with h
    · exact le_min (by exact_mod_cast hs) (by exact_mod_cast h.le)
    · positivity
  · refine resetPath.lt_runningSup_iff.2 ?_
    rcases lt_or_ge c 0 with h0 | h0
    · exact ⟨1 ⊓ t, inf_le_right, h0.trans_le (by rw [resetPath_apply]; split_ifs <;> positivity)⟩
    · obtain ⟨d, hcd, hd⟩ := exists_between hc
      lift d to ℝ≥0 using h0.trans hcd.le
      obtain ⟨hdt, hd1⟩ := lt_min_iff.1 hd
      exact ⟨d, by exact_mod_cast hdt.le, by
        rwa [resetPath_apply, ite_eq_left (by exact_mod_cast hd1)]⟩

/-- The supremum time of `resetPath` at `2` is `1`, and its value there is not the supremum. -/
example : resetPath.supTime 2 = 1 ∧ resetPath 1 = 0 ∧ resetPath.runningSup 2 = 1 := by
  refine ⟨eq_of_forall_ge_iff fun s ↦ ?_, by simp [resetPath_apply], by simp [runningSup_resetPath]⟩
  rw [supTime_le_iff, runningSup_resetPath, runningSup_resetPath]
  simp

/-- The path equal to `u ↦ -u (1 - u)` on `[0, 1)` and to `-1` from `1` on. -/
def dipPath : Cadlag ℝ :=
  concat 1 (ofContinuous ⟨fun u : ℝ≥0 ↦ -((u : ℝ) * (1 - u)), by fun_prop⟩) (const (-1))

/-- The values of `dipPath`. -/
theorem dipPath_apply (t : ℝ≥0) :
    dipPath t = if t < 1 then -((t : ℝ) * (1 - t)) else -1 := by
  simp [dipPath, concat_apply]

/-- After time `0` the path is negative. -/
theorem dipPath_neg {t : ℝ≥0} (ht : 0 < t) : dipPath t < 0 := by
  rw [dipPath_apply]
  split_ifs with h
  · exact neg_neg_of_pos (mul_pos (NNReal.coe_pos.2 ht) (sub_pos.2 (by exact_mod_cast h)))
  · norm_num

/-- The running supremum of `dipPath` is `0`. -/
theorem runningSup_dipPath (t : ℝ≥0) : dipPath.runningSup t = 0 := by
  have h0 : dipPath 0 = 0 := by simp [dipPath_apply]
  refine le_antisymm (dipPath.runningSup_le_iff.2 fun s _ ↦ ?_)
    (h0.ge.trans (dipPath.le_runningSup zero_le))
  rcases eq_zero_or_pos s with rfl | hs
  · exact h0.le
  · exact (dipPath_neg hs).le

/-- At time `1` the path reaches its supremum as a left limit, away from its record times. -/
example : max (leftLim dipPath 1) (dipPath 1) = dipPath.runningSup 1 ∧
    (1 : ℝ≥0) ∉ closure {u | dipPath.runningSup u = dipPath u} := by
  constructor
  · have hlim : Tendsto dipPath (𝓝[<] 1) (𝓝 0) := by
      have h : Tendsto (fun u : ℝ≥0 ↦ -((u : ℝ) * (1 - u))) (𝓝 1) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [dipPath_apply, ite_eq_left (mem_Iio.1 hu)]
    have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
    rw [leftLim_eq_of_tendsto hlim, runningSup_dipPath, max_eq_left (dipPath_neg one_pos).le]
  · have h : {u | dipPath.runningSup u = dipPath u} ⊆ {0} := fun u hu ↦ by
      by_contra hne
      exact (dipPath_neg (pos_of_ne_zero hne)).ne (hu.symm.trans (runningSup_dipPath u))
    exact fun hmem ↦ one_ne_zero (closure_minimal h isClosed_singleton hmem)

end TauCeti.Examples.CadlagSupremumTime
