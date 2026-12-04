/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential.Basic

/-!
# Checks: the half-plane bound for the indicator potential `1_[0, T]`

For the potential `q = 1_[0, T]`, `T ≥ 0`:

* **Compact support.** The infinite-time transmission coefficient is the one at time `T`,
  `a(∞, z) = a(T, z)` on the closed upper half-plane, and both are those of the constant
  potential `1` (`TauCeti.Examples.DiracHalfPlaneBound.diracScatteringALimit_indicator`).
* **The half-plane bound.** `log |a(T, iy)| ≤ ‖q‖² / y = T / y` for every `y > 0`
  (`TauCeti.Examples.DiracHalfPlaneBound.log_norm_diracScatteringA_indicator_le`).
* **The bound degenerates as `y → 0`.** On the real axis, `|a(T, 0)| = cosh T`
  (`TauCeti.Examples.DiracHalfPlaneBound.norm_diracScatteringA_indicator_zero`), so
  `log |a(T, 0)| = log cosh T` is unbounded in `T`
  (`TauCeti.Examples.DiracHalfPlaneBound.tendsto_log_norm_diracScatteringA_indicator_zero`).
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace TauCeti.Examples.DiracHalfPlaneBound

/-- At time `T ≥ 0` the scattering functions of `1_[0, T]` are those of the constant potential
`1`. -/
theorem diracScatteringA_indicator {T : ℝ} (hT : 0 ≤ T) (z : ℂ) :
    diracScatteringA ((Icc 0 T).indicator fun _ ↦ 1) T z = diracScatteringA (fun _ ↦ 1) T z := by
  rw [diracScatteringA_def, diracScatteringA_def, diracScatteringMatrix_indicator hT]

/-- **Compact support.** For `q = 1_[0, T]`, `a(∞, z) = a(T, z)` on the closed upper half-plane. -/
theorem diracScatteringALimit_indicator {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 ≤ z.im) :
    diracScatteringALimit ((Icc 0 T).indicator fun _ ↦ 1) z =
      diracScatteringA (fun _ ↦ 1) T z := by
  rw [← diracScatteringA_indicator hT]
  refine diracScatteringALimit_eq_diracScatteringA_of_ae_eq_zero
    (integrableOn_const (by simp) |>.indicator measurableSet_Icc |>.mono_set subset_rfl) hT hz ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact indicator_of_notMem (fun h : s ∈ Icc 0 T ↦ (not_le.2 (mem_Ioi.1 hs)) h.2) _

/-- **The half-plane bound.** For `q = 1_[0, T]`, `log |a(T, iy)| ≤ ‖q‖² / y = T / y`. -/
theorem log_norm_diracScatteringA_indicator_le {T y : ℝ} (hT : 0 ≤ T) (hy : 0 < y) :
    Real.log ‖diracScatteringA ((Icc 0 T).indicator fun _ ↦ 1) T (y * I)‖ ≤ T / y := by
  rw [diracScatteringA_indicator hT]
  have hq : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Icc 0 T)) := memLp_const _
  have h := log_norm_diracScatteringA_le_lpNorm_sq_div hq hT (z := y * I) (by simpa using hy)
  have hnorm : lpNorm (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Icc 0 T)) ^ 2 = T := by
    rw [lpNorm_const' two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc_of_le hT,
      sub_zero, ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    norm_num
  rw [hnorm, mul_I_im, ofReal_re] at h
  exact h

/-- On the real axis, `|a(T, 0)| = cosh T` for `q = 1_[0, T]`. -/
theorem norm_diracScatteringA_indicator_zero {T : ℝ} (hT : 0 ≤ T) :
    ‖diracScatteringA ((Icc 0 T).indicator fun _ ↦ 1) T 0‖ = Real.cosh T := by
  rw [diracScatteringA_indicator hT, diracScatteringA_const_zero, norm_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos T)]

/-- **The bound degenerates as `y → 0`.** For `q = 1_[0, T]`, `log |a(T, 0)| = log cosh T` tends
to infinity with `T`, although `log |a(T, iy)| ≤ T / y` for every `y > 0`. -/
theorem tendsto_log_norm_diracScatteringA_indicator_zero :
    Tendsto (fun T : ℝ ↦ Real.log ‖diracScatteringA ((Icc 0 T).indicator fun _ ↦ 1) T 0‖) atTop
      atTop := by
  -- `log cosh T ≥ log (e^T / 2) = T - log 2`
  have h : Tendsto (fun T : ℝ ↦ T - Real.log 2) atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_id
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [norm_diracScatteringA_indicator_zero hT]
  have hle : Real.exp T / 2 ≤ Real.cosh T := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-T)]
  calc T - Real.log 2 = Real.log (Real.exp T / 2) := by
        rw [Real.log_div (Real.exp_pos T).ne' two_ne_zero, Real.log_exp]
    _ ≤ Real.log (Real.cosh T) := Real.log_le_log (by positivity) hle

end TauCeti.Examples.DiracHalfPlaneBound
