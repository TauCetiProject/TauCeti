/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cutoffs of discs in `ℂ`

The smooth bump function `TauCeti.unitDiscCutoff` on `ℂ`, centred at `0`, is equal to `1` on the
closed unit disc and to `0` outside the open disc of radius `2`
(`TauCeti.unitDiscCutoff_of_norm_le_one`, `TauCeti.unitDiscCutoff_of_two_le_norm`); its
topological support is the closed disc of radius `2` (`ContDiffBump.tsupport_eq` together with
`TauCeti.unitDiscCutoff_rOut`).

For `R ≥ 0` and `ε > 0`, a continuous compactly supported cutoff on `ℂ` with values in `[0, 1]`
is equal to `1` on the closed disc of radius `R` and has integral at most `π (R + ε) ^ 2`, the
area of the disc of radius `R + ε` (`TauCeti.exists_cutoff_integral_le`).
-/

public noncomputable section

namespace TauCeti

open MeasureTheory Metric Set

/-- A smooth cutoff on `ℂ`, equal to `1` on the closed unit disc and to `0` outside the open
disc of radius `2`. -/
def unitDiscCutoff : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff `TauCeti.unitDiscCutoff` equals `1` on the closed disc of radius `1`. -/
@[simp]
theorem unitDiscCutoff_rIn : unitDiscCutoff.rIn = 1 := (rfl)

/-- The cutoff `TauCeti.unitDiscCutoff` is supported in the closed disc of radius `2`. -/
@[simp]
theorem unitDiscCutoff_rOut : unitDiscCutoff.rOut = 2 := (rfl)

/-- The cutoff `TauCeti.unitDiscCutoff` equals `1` on the closed unit disc. -/
@[simp]
theorem unitDiscCutoff_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : unitDiscCutoff z = 1 :=
  unitDiscCutoff.one_of_mem_closedBall (by simpa using hz)

/-- The cutoff `TauCeti.unitDiscCutoff` vanishes outside the open disc of radius `2`. -/
@[simp]
theorem unitDiscCutoff_of_two_le_norm {z : ℂ} (hz : 2 ≤ ‖z‖) : unitDiscCutoff z = 0 :=
  unitDiscCutoff.zero_of_le_dist (by simpa using hz)

/-- A cutoff function equal to one on the disc of radius `R`, with integral at most the area of the
disc of radius `R + ε`. -/
theorem exists_cutoff_integral_le {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ β : ℂ → ℝ, Continuous β ∧ HasCompactSupport β ∧ (∀ v, 0 ≤ β v) ∧ (∀ v, β v ≤ 1) ∧
      (∀ v, ‖v‖ ≤ R → β v = 1) ∧ ∫ v, β v ≤ Real.pi * (R + ε) ^ 2 := by
  obtain ⟨β, h1, h0, hc, h01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : ℂ) R) (isOpen_ball (x := (0 : ℂ)) (ε := R + ε)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (closedBall_subset_ball (by linarith)))
  refine ⟨β, β.continuous, hc, fun v ↦ (h01 v).1, fun v ↦ (h01 v).2,
    fun v hv ↦ h1 (by simpa using hv), ?_⟩
  calc ∫ v, β v ≤ ∫ v, (ball (0 : ℂ) (R + ε)).indicator (fun _ ↦ (1 : ℝ)) v := by
        refine integral_mono (β.continuous.integrable_of_hasCompactSupport hc)
          ((integrable_indicator_iff measurableSet_ball).2
            (integrableOn_const measure_ball_lt_top.ne)) fun v ↦ ?_
        by_cases hv : v ∈ ball (0 : ℂ) (R + ε)
        · simpa [indicator_of_mem hv] using (h01 v).2
        · rw [indicator_of_notMem hv, h0 hv, Pi.zero_apply]
    _ = Real.pi * (R + ε) ^ 2 := by
        rw [integral_indicator measurableSet_ball, setIntegral_const,
          Complex.volume_real_ball 0 (by positivity), smul_eq_mul, mul_one]

end TauCeti
