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
  uniform distance is approached before time `1 / 2` but not attained;
* the hypothesis of `Filter.Tendsto.tendstoInDistribution_unitStepPath_iff_interpolate` that the
  speeds tend to infinity cannot be dropped: at speed `1`, the polygonal path of `0, 1, 2, …` is
  continuous, but its step path jumps at time `1`;
* convergence in law of the step paths to a discontinuous path does not imply that of the polygonal
  paths, even if the speeds tend to infinity: at speed `2 (i + 1)`, the sequence with a single step
  from `0` to `1` at index `i + 1` has the step path `𝟙_{[1/2, 1]}` for every `i`, but the polygonal
  paths do not converge in law in `C([0,1]; ℝ)`.
-/

open Filter MeasureTheory Set TauCeti.CadlagUnit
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
  simp

/-- The hypothesis `0 ≤ M` of `dist_unitStepPath_ofContinuous_interpolate_le` cannot be dropped: at
speed `0` there are no increments. -/
example : ¬∀ (n : ℕ) (w : ℕ → ℝ) (M : ℝ), (∀ j < n, |w (j + 1) - w j| ≤ M) →
    dist (unitStepPath n w) (ofContinuous (interpolate n w)) ≤ M := fun h ↦ by
  have := h 0 0 (-1) (by simp)
  linarith [dist_nonneg.trans this]

/-- For `0, 1, 0, 0, …` at speed `2`, the step path and the polygonal path are at distance less than
the largest increment `1` at every time. -/
example (t : I) :
    dist (unitStepPath 2 (Pi.single 1 1 : ℕ → ℝ) t) (interpolate 2 (Pi.single 1 1) t) < 1 := by
  have h : 0 ≤ 2 * (t : ℝ) - ⌊2 * (t : ℝ)⌋₊ :=
    sub_nonneg.2 (Nat.floor_le (mul_nonneg zero_le_two t.property.1))
  have hinc (j : ℕ) : |(Pi.single 1 1 : ℕ → ℝ) (j + 1) - (Pi.single 1 1 : ℕ → ℝ) j| ≤ 1 := by
    rcases j with _ | _ | j <;> simp
  have herr := abs_interpolate_apply_sub_eq 2 (Pi.single 1 1) t
  rw [Nat.cast_ofNat] at herr
  rw [unitStepPath_apply_eq_natFloor_coe, NNReal.coe_ofNat, dist_comm, Real.dist_eq, herr]
  exact (mul_le_of_le_one_right h (hinc _)).trans_lt (Nat.self_sub_floor_lt_one _)

/-- For `0, 1, 0, 0, …` at speed `2`, the uniform distance between the step path and the polygonal
path is the largest increment `1`, approached as `t ↑ 1 / 2`. -/
example : IsLUB (range fun t : I ↦
    dist (unitStepPath 2 (Pi.single 1 1 : ℕ → ℝ) t) (interpolate 2 (Pi.single 1 1) t)) 1 := by
  refine ⟨forall_mem_range.2 fun t ↦ ?_, fun b hb ↦ le_of_forall_lt fun c hc ↦ ?_⟩
  · refine dist_unitStepPath_apply_interpolate_apply_le (n := 2) zero_le_one (fun j _ ↦ ?_) t
    rcases j with _ | _ | j <;> simp
  -- At time `u / 2` with `u < 1`, the step path is at `0` and the polygonal path at `u`.
  obtain ⟨u, hcu, hu⟩ := exists_between (max_lt hc one_pos)
  obtain ⟨hcu, hu0⟩ := max_lt_iff.1 hcu
  let t : I := ⟨u / 2, by linarith, by linarith⟩
  have ht : 2 * (t : ℝ) = u := mul_div_cancel₀ u two_ne_zero
  have hfloor : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.2 hu
  have hstep : unitStepPath 2 (Pi.single 1 1 : ℕ → ℝ) t = 0 := by
    rw [unitStepPath_apply_eq_natFloor_coe, NNReal.coe_ofNat, ht, hfloor]
    simp
  have hpoly : interpolate 2 (Pi.single 1 1) t = u := by
    have hmem : (2 : ℕ) * (t : ℝ) ∈ Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) := by
      simp [ht, hu0.le, hu.le]
    simp [interpolate_apply_of_mem_Icc _ hmem, ht]
  refine hcu.trans_le (hb ⟨t, ?_⟩)
  simp only [hstep, hpoly, dist_zero_left, Real.norm_of_nonneg hu0.le]

/-- The hypothesis `Tendsto n l atTop` of
`Filter.Tendsto.tendstoInDistribution_unitStepPath_iff_interpolate` cannot be dropped: at
constant speed `1`, the polygonal paths of the deterministic sequence `0, 1, 2, …` do not depend on
the index, so they converge in law, but the step paths do not converge in law to the same limit. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    TendstoInDistribution (fun (_ : ℕ) (_ : Ω) ↦ interpolate 1 (fun j ↦ (j : ℝ))) atTop
        (fun _ : Ω ↦ interpolate 1 fun j ↦ (j : ℝ)) (fun _ ↦ P) P ∧
      ¬TendstoInDistribution (fun (_ : ℕ) (_ : Ω) ↦ unitStepPath (1 : ℕ) (fun j ↦ (j : ℝ))) atTop
        (fun _ : Ω ↦ ofContinuous (interpolate 1 fun j ↦ (j : ℝ))) (fun _ ↦ P) P := by
  refine ⟨.const_const, fun h ↦ ?_⟩
  -- The only increment is `1`, so the largest increments do not tend to `0`.
  have hinc := tendstoInProbability_iff_dist.1 (h.tendstoInProbability_iSup_dist_of_unitStepPath
    (.of_forall fun _ ↦ by simpa only [coe_ofContinuous] using ContinuousMap.continuous _))
    1 one_pos
  simp at hinc

/-- The step from `0` to `1` at index `i + 1`, run at speed `2 (i + 1)`, has the step path
`𝟙_{[1/2, 1]}` for every `i`. -/
example (i : ℕ) (t : I) :
    unitStepPath (2 * (i + 1) : ℕ) (fun j ↦ if i + 1 ≤ j then (1 : ℝ) else 0) t =
      if 1 / 2 ≤ (t : ℝ) then 1 else 0 := by
  rw [unitStepPath_apply_eq_natFloor_coe]
  refine if_congr ?_ rfl rfl
  rw [Nat.le_floor_iff' i.succ_ne_zero, NNReal.coe_natCast]
  push_cast
  constructor <;> intro h <;> nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- The polygonal paths of these sequences do not converge in law in `C([0,1]; ℝ)`, whatever the
limit: their speeds tend to infinity, but the largest increment stays equal to `1`. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬TendstoInDistribution (fun (i : ℕ) (_ : Ω) ↦
      interpolate (2 * (i + 1)) fun j ↦ if i + 1 ≤ j then (1 : ℝ) else 0) atTop Z
      (fun _ ↦ P) P' := by
  intro h
  have hspeed : Tendsto (fun i : ℕ ↦ 2 * (i + 1)) atTop atTop :=
    (tendsto_add_atTop_nat 1).const_mul_atTop' two_pos
  have hinc := tendstoInProbability_iff_dist.1
    (h.tendstoInProbability_iSup_abs_sub_of_interpolate hspeed) 1 one_pos
  -- The increment of index `i` is `1`.
  have hle (i : ℕ) : 1 ≤ ⨆ j : Fin (2 * (i + 1)),
      |(if i + 1 ≤ (j : ℕ) + 1 then (1 : ℝ) else 0) - if i + 1 ≤ (j : ℕ) then 1 else 0| := by
    refine le_of_eq_of_le ?_ (Finite.le_ciSup _ (⟨i, by lia⟩ : Fin (2 * (i + 1))))
    simp
  have huniv (i : ℕ) : {_ω : Ω | 1 ≤ dist (⨆ j : Fin (2 * (i + 1)),
      |(if i + 1 ≤ (j : ℕ) + 1 then (1 : ℝ) else 0) - if i + 1 ≤ (j : ℕ) then 1 else 0|) 0} =
      univ :=
    eq_univ_of_forall fun _ ↦ by simpa using (hle i).trans (le_abs_self _)
  simp only [huniv, measure_univ, tendsto_const_nhds_iff] at hinc
  exact one_ne_zero hinc

end TauCeti.Examples.SkorokhodUnitStepPath
