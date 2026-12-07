/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
import TauCeti.Analysis.ODE.DiracSystem.Scattering.Constant
import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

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

/-- **Compact support.** For `q = 1_[0, T]`, `a(∞, z) = a(T, z)` on the closed upper half-plane. -/
theorem diracScatteringALimit_indicator {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 ≤ z.im) :
    diracScatteringALimit ((Icc 0 T).indicator fun _ ↦ 1) z =
      diracScatteringA (fun _ ↦ 1) T z := by
  rw [← diracScatteringA_indicator hT]
  refine diracScatteringALimit_eq_diracScatteringA_of_ae_eq_zero
    (integrableOn_const (by simp) |>.indicator measurableSet_Icc) hT hz ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact indicator_of_notMem (fun h : s ∈ Icc 0 T ↦ (not_le.2 (mem_Ioi.1 hs)) h.2) _

/-- **The half-plane bound.** For `q = 1_[0, T]`, `log |a(T, iy)| ≤ ‖q‖² / y = T / y`. -/
theorem log_norm_diracScatteringA_indicator_le {T y : ℝ} (hT : 0 ≤ T) (hy : 0 < y) :
    Real.log ‖diracScatteringA ((Icc 0 T).indicator fun _ ↦ 1) T (y * I)‖ ≤ T / y := by
  rw [diracScatteringA_indicator hT]
  have hq : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Icc 0 T)) := memLp_const _
  have h := log_norm_diracScatteringA_le_lpNorm_sq_div hq hT (z := y * I) (by simpa using hy)
  have hnorm : lpNorm (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Icc 0 T)) ^ 2 = T := by
    rw [lpNorm_const' two_ne_zero ENNReal.ofNat_ne_top]
    simp [Real.volume_real_Icc_of_le hT, ← Real.rpow_natCast, ← Real.rpow_mul hT]
  rw [hnorm, mul_I_im, ofReal_re] at h
  exact h

/-- On the real axis, `|a(T, 0)| = cosh T` for `q = 1_[0, T]`. -/
theorem norm_diracScatteringA_indicator_zero {T : ℝ} (hT : 0 ≤ T) :
    ‖diracScatteringA ((Icc 0 T).indicator fun _ ↦ 1) T 0‖ = Real.cosh T := by
  rw [diracScatteringA_indicator hT, diracScatteringA_const_zero]
  simp [-ofReal_cosh, (Real.cosh_pos T).le]

/-- **The bound degenerates as `y → 0`.** For `q = 1_[0, T]`, `log |a(T, 0)| = log cosh T` tends
to infinity with `T`, although `log |a(T, iy)| ≤ T / y` for every `y > 0`. -/
theorem tendsto_log_norm_diracScatteringA_indicator_zero :
    Tendsto (fun T : ℝ ↦ Real.log ‖diracScatteringA ((Icc 0 T).indicator fun _ ↦ 1) T 0‖) atTop
      atTop := by
  -- `log cosh T ≥ T - log 2`
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-Real.log 2) tendsto_id)
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [norm_diracScatteringA_indicator_zero hT]
  simpa [abs_of_nonneg hT, sub_eq_add_neg] using Real.abs_sub_log_two_le_log_cosh T

end TauCeti.Examples.DiracHalfPlaneBound
