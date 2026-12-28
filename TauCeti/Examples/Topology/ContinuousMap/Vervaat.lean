/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Vervaat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Examples of Vervaat transforms of continuous paths

The Vervaat transform of `s ↦ sin (2 π s)`, whose minimum is at the time `3 / 4`, is
`t ↦ 1 - cos (2 π t)`. Adding an affine function `s ↦ c s + d` to the path does not change the
transform.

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
open scoped Real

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

/-- The path `s ↦ sin (2 π s) + c s + d`. -/
def sinAddAffine (c d : ℝ) : C(I, ℝ) :=
  ⟨fun s ↦ Real.sin (2 * π * s) + c * s + d, by fun_prop⟩

/-- Unfolding `sinAddAffine`. -/
theorem sinAddAffine_apply (c d : ℝ) (s : I) :
    sinAddAffine c d s = Real.sin (2 * π * s) + c * s + d := (rfl)

/-- The drift correction removes the linear term. -/
theorem driftCorrected_sinAddAffine (c d : ℝ) :
    driftCorrected (sinAddAffine c d) = sinAddAffine 0 d := by
  ext s
  simp [sinAddAffine_apply]
  ring

/-- Centred at its minimum time `3 / 4`, the sine path is `x ↦ -cos (2 π x)`. -/
private theorem sin_two_pi_mul_add (x : ℝ) :
    Real.sin (2 * π * (3 / 4 + x)) = -Real.cos (2 * π * x) := by
  rw [show 2 * π * (3 / 4 + x) = 2 * π * x + π / 2 + π by ring, Real.sin_add_pi,
    Real.sin_add_pi_div_two]

/-- The sine path takes the value `-1` at the time `3 / 4`. -/
private theorem sin_two_pi_mul_three_quarters : Real.sin (2 * π * (3 / 4)) = -1 := by
  simpa using sin_two_pi_mul_add 0

/-- The first minimum time of `s ↦ sin (2 π s) + d` is `3 / 4`. -/
theorem firstArgmin_sinAddAffine_zero (d : ℝ) :
    (firstArgmin (sinAddAffine 0 d) : ℝ) = 3 / 4 := by
  set s := firstArgmin (sinAddAffine 0 d) with hs
  have h := apply_firstArgmin_le (sinAddAffine 0 d) ⟨3 / 4, by norm_num, by norm_num⟩
  simp only [← hs, sinAddAffine_apply, sin_two_pi_mul_three_quarters] at h
  obtain ⟨k, hk⟩ := Real.sin_eq_neg_one_iff.1
    (le_antisymm (by linarith) (Real.neg_one_le_sin (2 * π * s)))
  have hk' : (s : ℝ) = k - 1 / 4 := by
    field_simp at hk
    linarith
  have h1 : k = 1 := by
    have h0 : (0 : ℝ) < k := by linarith [nonneg s]
    have h2 : (k : ℝ) < 2 := by linarith [le_one s]
    norm_cast at h0 h2
    omega
  rw [hk', h1]
  norm_num

/-- For all `c` and `d`, the Vervaat transform of `s ↦ sin (2 π s) + c s + d` is
`t ↦ 1 - cos (2 π t)`. -/
example (c d : ℝ) (t : I) : vervaat (sinAddAffine c d) t = 1 - Real.cos (2 * π * t) := by
  have hu := firstArgmin_sinAddAffine_zero d
  rw [vervaat_def, driftCorrected_sinAddAffine]
  rcases le_total ((firstArgmin (sinAddAffine 0 d) : ℝ) + t) 1 with h | h
  · rw [cyclicShift_apply_of_add_le_one _ h]
    simp only [driftCorrected_sinAddAffine, sinAddAffine_apply, hu,
      sin_two_pi_mul_add, sin_two_pi_mul_three_quarters]
    ring
  · rw [cyclicShift_apply_of_one_le_add _ h]
    simp only [driftCorrected_sinAddAffine, sinAddAffine_apply, hu,
      sin_two_pi_mul_three_quarters]
    rw [show 2 * π * (3 / 4 + t - 1) = 2 * π * (3 / 4 + t) - 2 * π by ring, Real.sin_sub_two_pi,
      sin_two_pi_mul_add]
    ring

end TauCeti.Examples.Vervaat
