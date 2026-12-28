/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Vervaat

/-!
# The Vervaat transform of a path with two minimum times

The piecewise linear path through `(0, 1), (1/4, 0), (1/2, 2), (3/4, 0), (1, 1)` attains its minimum
at the two times `1/4` and `3/4`. Its Vervaat transform starts from the first one and takes the
values `0, 2, 0, 1, 0` at the times `0, 1/4, 1/2, 3/4, 1`. If the value at `1/4` is raised to
`ε > 0`, the only minimum time is `3/4` and the transform takes the values `0, 1, ε, 2, 0`,
which do not converge to the previous ones as `ε → 0`. So the hypothesis of a unique minimum time in
`TauCeti.continuousAt_vervaat` cannot be dropped.

The path is its own time reversal, but its Vervaat transform is not. So the Vervaat transform does
not commute with time reversal at this path, and the hypothesis of a unique minimum time in
`TauCeti.vervaat_comp_symm_of_unique_min` cannot be dropped either.
-/

public section

noncomputable section

open ContinuousMap Filter Topology unitInterval

namespace TauCeti.Examples.Vervaat

/-- The piecewise linear path through `(0, 1), (1/4, ε), (1/2, 2), (3/4, 0), (1, 1)`. -/
def twoValleys (ε : ℝ) : C(I, ℝ) :=
  interpolate 4 fun k ↦ [1, ε, 2, 0, 1].getD k 0

/-- Unfolding `twoValleys`. -/
theorem twoValleys_def (ε : ℝ) :
    twoValleys ε = interpolate 4 fun k ↦ [1, ε, 2, 0, 1].getD k 0 := (rfl)

/-- With valleys of the same depth, the transform starts from the first one. -/
theorem vervaat_twoValleys_zero :
    vervaat (twoValleys 0) = interpolate 4 fun k ↦ [0, 2, 0, 1, 0].getD k 0 := by
  rw [twoValleys_def, vervaat_interpolate (m := 1) (by norm_num)
    (fun k hk ↦ by interval_cases k; simp) fun k _ hk ↦ by interval_cases k <;> simp,
    driftCorrected_eq_self_of_apply_zero_eq_apply_one (by simp)]
  exact interpolate_congr fun k hk ↦ by interval_cases k <;> simp

/-- If the first valley is higher, the transform starts from the second one. -/
theorem vervaat_twoValleys_of_pos {ε : ℝ} (hε : 0 < ε) :
    vervaat (twoValleys ε) = interpolate 4 fun k ↦ [0, 1, ε, 2, 0].getD k 0 := by
  rw [twoValleys_def, vervaat_interpolate (m := 3) (by norm_num)
    (fun k hk ↦ by interval_cases k <;> simp [hε]) fun k _ hk ↦ by interval_cases k <;> simp,
    driftCorrected_eq_self_of_apply_zero_eq_apply_one (by simp)]
  exact interpolate_congr fun k hk ↦ by interval_cases k <;> simp

/-- The path `twoValleys ε` depends continuously on `ε`. -/
theorem continuous_twoValleys : Continuous twoValleys :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simp only [Function.uncurry_def, twoValleys_def, interpolate_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
    fun_prop

/-- As `ε` tends to `0`, the transform of `twoValleys ε` does not tend to that of `twoValleys 0`. -/
theorem not_continuousAt_vervaat_twoValleys :
    ¬ ContinuousAt (fun ε ↦ vervaat (twoValleys ε)) 0 := by
  intro h
  let t : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have ht : ((4 : ℕ) : ℝ) * t = (1 : ℕ) := by simp [t]
  have hlim : Tendsto (fun ε ↦ vervaat (twoValleys ε) t) (𝓝[>] 0) (𝓝 (vervaat (twoValleys 0) t)) :=
    ((continuous_eval_const t).continuousAt.comp h).tendsto.mono_left nhdsWithin_le_nhds
  have hone : (fun ε ↦ vervaat (twoValleys ε) t) =ᶠ[𝓝[>] 0] fun _ ↦ 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [vervaat_twoValleys_of_pos hε, interpolate_apply_of_mul_eq _ ht]
    simp
  have := tendsto_nhds_unique (hlim.congr' hone) tendsto_const_nhds
  rw [vervaat_twoValleys_zero, interpolate_apply_of_mul_eq _ ht] at this
  norm_num at this

/-- The Vervaat transform is not continuous at a path with two minimum times. -/
example : ¬ ContinuousAt vervaat (twoValleys 0) := fun h ↦
  not_continuousAt_vervaat_twoValleys (h.comp continuous_twoValleys.continuousAt)

/-- The path with two valleys of the same depth is its own time reversal. -/
theorem twoValleys_zero_comp_symm :
    (twoValleys 0).comp ⟨σ, continuous_symm⟩ = twoValleys 0 := by
  rw [twoValleys_def, interpolate_comp_symm]
  exact interpolate_congr fun k hk ↦ by interval_cases k <;> simp

/-- The Vervaat transform does not commute with time reversal at a path with two minimum times: at
time `1 / 4`, the transform of the reversed path is `2` and the reversed transform is `1`. -/
example : vervaat ((twoValleys 0).comp ⟨σ, continuous_symm⟩) ≠
    (vervaat (twoValleys 0)).comp ⟨σ, continuous_symm⟩ := by
  intro h
  let t : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have ht : ((4 : ℕ) : ℝ) * t = (1 : ℕ) := by simp [t]
  have h := DFunLike.congr_fun h t
  rw [twoValleys_zero_comp_symm, vervaat_twoValleys_zero, interpolate_comp_symm,
    interpolate_apply_of_mul_eq _ ht, interpolate_apply_of_mul_eq _ ht] at h
  norm_num at h

end TauCeti.Examples.Vervaat
