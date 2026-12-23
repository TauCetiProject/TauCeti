/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Unit.StepPath
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Checks: step paths on the unit interval and their polygonal paths

These examples check the statements of
`TauCeti.Probability.Process.SkorokhodSpace.Unit.StepPath` on explicit sequences:

* at speed `1`, the step path of `0, 1, 2, …` is `0` on `[0, 1)` and `1` at time `1`;
* at speed `0`, the step path and the polygonal path are both constant at the first term, so the
  bound `M` on their distance has to be nonnegative, although there are no increments to bound;
* the bound of the uniform distance between the step path and the polygonal path by the largest
  increment is sharp: for the sequence `0, 1, 0, 0, …` at speed `2` both are equal to `1`, and the
  uniform distance is approached before time `1 / 2` but not attained.
-/

open Set TauCeti.CadlagUnit
open scoped NNReal unitInterval

public noncomputable section

namespace TauCeti.Examples.SkorokhodUnitStepPath

/-- At speed `1`, the step path of `0, 1, 2, …` jumps at time `1`, where it is right-continuous. -/
example (t : I) : unitStepPath 1 (fun j ↦ (j : ℝ)) t = if t = 1 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have : ⌊unitInterval.toNNReal t⌋₊ = 0 :=
      Nat.floor_eq_zero.2 (unitInterval.toNNReal_lt_one_iff.2 (unitInterval.lt_one_iff_ne_one.2 h))
    simp [this]

/-- At speed `0`, the step path and the polygonal path are the same constant path. -/
example (w : ℕ → ℝ) : unitStepPath 0 w = ofContinuous (interpolate 0 w) := by
  ext t
  simp [interpolate_apply_of_mul_eq (n := 0) (k := 0) w (s := t) (by simp)]

/-- The hypothesis `0 ≤ M` of `dist_unitStepPath_ofContinuous_interpolate_le` cannot be dropped: at
speed `0` there are no increments. -/
example : ¬∀ (n : ℕ) (w : ℕ → ℝ) (M : ℝ), (∀ j < n, |w (j + 1) - w j| ≤ M) →
    dist (unitStepPath n w) (ofContinuous (interpolate n w)) ≤ M := fun h ↦ by
  have := h 0 0 (-1) (by simp)
  linarith [dist_nonneg.trans this]

/-- The sequence `0, 1, 0, 0, …`. -/
def tent (j : ℕ) : ℝ := if j = 1 then 1 else 0

/-- The values of the sequence `0, 1, 0, 0, …`. -/
theorem tent_apply (j : ℕ) : tent j = if j = 1 then 1 else 0 := by rfl

/-- The increments of the sequence `0, 1, 0, 0, …` are at most `1` in absolute value. -/
theorem abs_tent_sub_le (j : ℕ) : |tent (j + 1) - tent j| ≤ 1 := by
  rw [tent_apply, tent_apply]
  split_ifs <;> norm_num

/-- For `0, 1, 0, 0, …` at speed `2`, the step path and the polygonal path are at distance less than
the largest increment `1` at every time. -/
theorem dist_tent_lt (t : I) : dist (unitStepPath 2 tent t) (interpolate 2 tent t) < 1 := by
  have h₁ : (⌊2 * (t : ℝ)⌋₊ : ℝ) ≤ 2 * t := Nat.floor_le (mul_nonneg zero_le_two t.property.1)
  have h₂ : 2 * (t : ℝ) < ⌊2 * (t : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [unitStepPath_apply_eq_natFloor_coe, NNReal.coe_ofNat,
    interpolate_apply_of_mem_Icc (n := 2) tent ⟨h₁, h₂.le⟩, Nat.cast_ofNat, dist_self_add_right,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 h₁)]
  exact (mul_le_of_le_one_right (sub_nonneg.2 h₁) (abs_tent_sub_le _)).trans_lt (by linarith)

/-- For `0, 1, 0, 0, …` at speed `2`, the uniform distance between the step path and the polygonal
path is the largest increment `1`, approached as `t ↑ 1 / 2`. -/
example : IsLUB (range fun t : I ↦ dist (unitStepPath 2 tent t) (interpolate 2 tent t)) 1 := by
  refine ⟨forall_mem_range.2 fun t ↦ (dist_tent_lt t).le, fun b hb ↦ le_of_forall_lt fun c hc ↦ ?_⟩
  -- At time `u / 2` with `u < 1`, the step path is at `0` and the polygonal path at `u`.
  obtain ⟨u, hcu, hu⟩ := exists_between (max_lt hc one_pos)
  obtain ⟨hcu, hu0⟩ := max_lt_iff.1 hcu
  let t : I := ⟨u / 2, by linarith, by linarith⟩
  have ht : 2 * (t : ℝ) = u := mul_div_cancel₀ u two_ne_zero
  have hfloor : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.2 hu
  have hstep : unitStepPath 2 tent t = 0 := by
    rw [unitStepPath_apply_eq_natFloor_coe, NNReal.coe_ofNat, ht, hfloor]
    simp [tent_apply]
  have hpoly : interpolate 2 tent t = u := by
    have hmem : (2 : ℕ) * (t : ℝ) ∈ Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) := by
      simp [ht, hu0.le, hu.le]
    simp [interpolate_apply_of_mem_Icc tent hmem, ht, tent_apply]
  refine hcu.trans_le (hb ⟨t, ?_⟩)
  simp only [hstep, hpoly, dist_zero_left, Real.norm_of_nonneg hu0.le]

end TauCeti.Examples.SkorokhodUnitStepPath
