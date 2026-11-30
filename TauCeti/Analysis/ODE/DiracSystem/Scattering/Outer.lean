/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel
public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Normalized

/-!
# The normalized outer function of finite-time Dirac scattering

The finite-time scattering function is the outer function with its real-axis logarithmic
modulus as data and normalization one at infinity.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-- For a complex potential square-integrable on the finite interval, the scattering function
is the normalized outer function of its real-axis logarithmic modulus. -/
theorem eqOn_diracScatteringA_upperHalfPlaneOuterNormalized {q : ℝ → ℂ} {t : ℝ}
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    EqOn (diracScatteringA q t)
      (upperHalfPlaneOuterNormalized (fun x : ℝ ↦ Real.log ‖diracScatteringA q t x‖))
      upperHalfPlaneSet := by
  have hqI : IntegrableOn q (Icc 0 t) := hq.integrable (by norm_num)
  have h := tendsto_diracScatteringA_diracScatteringB_cocompact hqI ht
  have hF := continuous_fst.continuousAt.tendsto.comp h
  have hpath : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) atTop
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
    apply tendsto_inf.2
    refine ⟨?_, tendsto_principal.mpr ?_⟩
    · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop.2 fun R ↦ ?_
      filter_upwards [eventually_ge_atTop R] with y hy
      simpa only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] using
        hy.trans (le_abs_self y)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      simpa only [mem_ofPred_eq, mul_I_im, ofReal_re] using hy
  apply eqOn_upperHalfPlaneOuterNormalized_of_log (integrable_log_norm_diracScatteringA hq ht)
    (differentiable_diracScatteringA (uIcc_of_le ht ▸ hqI)).differentiableOn
    (fun z hz ↦ diracScatteringA_ne_zero_of_im_nonneg hqI ht (show 0 < z.im from hz).le)
    (fun _ hz ↦ log_norm_diracScatteringA_eq_integral_upperHalfPlanePoissonKernel_mul hqI ht hz)
    (l := (atTop : Filter ℝ)) (z := fun y : ℝ ↦ (y : ℂ) * I)
  · refine tendsto_atTop.2 fun R ↦ ?_
    filter_upwards [eventually_ge_atTop R] with y hy
    simpa only [mul_I_im, ofReal_re] using hy
  · exact hF.comp hpath

end TauCeti
