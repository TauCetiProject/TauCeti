/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Bound
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.LogEquality
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential

/-!
# The logarithmic modulus of the Dirac transmission coefficient

The transmission coefficient and its reciprocal are bounded on the closed upper half-plane.
Its logarithmic modulus is the Poisson extension of its real-axis values. On the real line,
the scattering identity expresses the same logarithm using the reflection quotient.
For real potentials the transmission coefficient is positive on the positive imaginary axis.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval ENNReal Real Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ}

/-- The logarithmic modulus of the transmission coefficient is the Poisson integral of its
real-axis trace. -/
theorem log_norm_diracScatteringA_eq_integral_upperHalfPlanePoissonKernel_mul
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    Real.log ‖diracScatteringA q t z‖ =
      ∫ x : ℝ, upperHalfPlanePoissonKernel z x * Real.log ‖diracScatteringA q t x‖ := by
  have hd := differentiable_diracScatteringA (uIcc_of_le ht ▸ hq)
  exact log_norm_eq_integral_upperHalfPlanePoissonKernel_mul_log_norm_of_bdd_inv
    hd.differentiableOn hd.continuous.continuousOn
    (fun _ hw ↦ diracScatteringA_ne_zero_of_im_nonneg hq ht hw)
    (fun w hw ↦ norm_diracScatteringA_le hq ht (show 0 < w.im from hw).le)
    (fun w hw ↦ by
      have hw' : 0 < w.im := hw
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (one_le_norm_diracScatteringA hq ht hw'.le)) hz

/-- The real-axis logarithmic modulus is integrable against the Poisson measure. -/
theorem integrable_upperHalfPlanePoissonMeasure_log_norm_diracScatteringA
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ Real.log ‖diracScatteringA q t x‖) upperHalfPlanePoissonMeasure := by
  have hd := differentiable_diracScatteringA (uIcc_of_le ht ▸ hq)
  have hbd := integrable_upperHalfPlanePoissonMeasure_log_norm_upperHalfPlaneBoundaryFun
    hd.differentiableOn (fun w hw ↦ norm_diracScatteringA_le hq ht (show 0 < w.im from hw).le)
  simpa only [upperHalfPlaneBoundaryFun_eq_of_continuousOn hd.continuous.continuousOn] using hbd

/-- The high-imaginary-axis limit of `π y log |a(iy)|` recovers the mass of the real-axis
logarithmic modulus, allowing infinite mass. -/
theorem tendsto_ofReal_pi_mul_log_norm_diracScatteringA_mul_I
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    Tendsto (fun y : ℝ ↦ ENNReal.ofReal (π * y * Real.log ‖diracScatteringA q t (y * I)‖)) atTop
      (𝓝 (∫⁻ x : ℝ, ENNReal.ofReal (Real.log ‖diracScatteringA q t x‖))) := by
  let w (x : ℝ) := Real.log ‖diracScatteringA q t x‖
  have hw (x : ℝ) : 0 ≤ w x := Real.log_nonneg (one_le_norm_diracScatteringA hq ht (by simp))
  have hi : Integrable w upperHalfPlanePoissonMeasure :=
    integrable_upperHalfPlanePoissonMeasure_log_norm_diracScatteringA hq ht
  have hm := (aestronglyMeasurable_of_integrable_upperHalfPlanePoissonMeasure hi).aemeasurable
  let ν := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hν : IsPoissonFinite ν := by
    simpa only [ν, ← ofReal_norm, Real.norm_of_nonneg (hw _)] using
      isPoissonFinite_withDensity_enorm hi
  have hmass : ν univ = ∫⁻ x : ℝ, ENNReal.ofReal (w x) := withDensity_apply _ MeasurableSet.univ
    |>.trans (setLIntegral_univ _)
  have hlim := tendsto_ofReal_pi_mul_mul_upperHalfPlanePoissonIntegral_mul_I hν
  rw [hmass] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hA := log_norm_diracScatteringA_eq_integral_upperHalfPlanePoissonKernel_mul hq ht
    (z := (y : ℂ) * I) (by simpa only [mul_I_im, ofReal_re] using hy)
  have hP : upperHalfPlanePoissonIntegral ν (y * I) =
      ∫ x, upperHalfPlanePoissonKernel (y * I) x * w x := by
    rw [upperHalfPlanePoissonIntegral_def]
    dsimp only [ν]
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hm (.of_forall hw)]
    simp only [smul_eq_mul, mul_comm]
  rw [hP, ← hA]

/-- The real-axis reflection quotient satisfies
`log (1 - |b/a|²) = -2 log |a|`. -/
theorem log_one_sub_norm_diracScatteringB_div_A_sq
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (x : ℝ) :
    Real.log (1 - ‖diracScatteringB q t x / diracScatteringA q t x‖ ^ 2) =
      -2 * Real.log ‖diracScatteringA q t x‖ := by
  have ha : 0 < ‖diracScatteringA q t x‖ :=
    one_pos.trans_le (one_le_norm_diracScatteringA hq ht (by simp))
  have hsq := norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq hq ht x
  have hrel : 1 - ‖diracScatteringB q t x / diracScatteringA q t x‖ ^ 2 =
      (‖diracScatteringA q t x‖ ^ 2)⁻¹ := by
    rw [norm_div, div_pow, sub_eq_iff_eq_add, ← one_div, ← add_div,
      eq_div_iff (pow_ne_zero _ ha.ne')]
    linarith
  rw [hrel, Real.log_inv, Real.log_pow]
  ring

/-- For a real potential the transmission coefficient is a positive real number at every point
of the nonnegative imaginary axis. -/
theorem re_diracScatteringA_I_mul_pos (hq : IntegrableOn q (Icc 0 t))
    (hre : ∀ s ∈ Icc 0 t, (q s).im = 0) (ht : 0 ≤ t) {y : ℝ} (hy : 0 ≤ y) :
    0 < (diracScatteringA q t (I * y)).re := by
  let g (s : ℝ) := (diracScatteringA q t (I * s)).re
  have hqi : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hq
  have hc : Continuous g :=
    continuous_re.comp ((differentiable_diracScatteringA hqi).continuous.comp (by fun_prop))
  have hzero : 0 < g 0 := by
    dsimp only [g]
    rw [ofReal_zero, mul_zero,
      diracScatteringA_spectralParam_zero_of_im_eq_zero hqi (uIcc_of_le ht ▸ hre), ofReal_re]
    exact Real.cosh_pos _
  by_contra! hy'
  obtain ⟨s, hs, hg⟩ :=
    intermediate_value_Icc' hy hc.continuousOn ⟨hy', hzero.le⟩
  have him := im_diracScatteringA_I_mul hq hre ht s
  have hne := diracScatteringA_ne_zero_of_im_nonneg hq ht
    (z := I * s) (by simpa using hs.1)
  exact hne (Complex.ext (by exact hg) (by exact him))

end TauCeti
