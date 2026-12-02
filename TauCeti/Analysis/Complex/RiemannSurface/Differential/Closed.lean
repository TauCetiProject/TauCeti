/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.RealForm
import Mathlib.Analysis.Complex.Conformal

/-!
# Closed complex-linear one-forms on Riemann surfaces

A `C¹` complex-linear one-form on a Riemann surface is holomorphic if its exterior derivative
vanishes. In a chart, the exterior derivative of `f dz` on the pair `(1, i)` is
`i df(1) - df(i)`, so closedness gives the Cauchy–Riemann equation for the coefficient.
-/

public section

open Filter Set Topology

open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.RiemannSurface.OneForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 2 X]
  {ω : OneForm X}

/-- A complex-linear one-form with a `C¹` real form is holomorphic if its exterior derivative
vanishes. -/
theorem holomorphicAt_of_mextDeriv_toRoughForm_eq_zero
    (hω : IsSmoothForm 𝓘(ℝ, ℂ) 1 ω.toRoughForm) (hclosed : mextDeriv ω.toRoughForm = 0)
    (x : X) : ω.HolomorphicAt x := by
  let e := chartAt ℂ x
  have he : interior (extChartAt 𝓘(ℝ, ℂ) x).target = e.target := by
    simp only [e, mfld_simps, (chartAt ℂ x).open_target.interior_eq]
  have hchart : ContDiffOn ℝ 1 (ω.toRoughForm.inChartAt x) e.target := by
    rw [← he]
    have : IsManifold 𝓘(ℝ, ℂ) (1 + 1) X := by
      convert (inferInstance : IsManifold 𝓘(ℝ, ℂ) 2 X) using 1
      norm_num
    exact hω.contDiffOn_inChartAt_interior_target x
  rw [holomorphicAt_def]
  refine DifferentiableOn.analyticAt (s := e.target) ?_
    (e.open_target.mem_nhds (mem_chart_target ℂ x))
  intro z hz
  refine DifferentiableAt.differentiableWithinAt
    (differentiableAt_complex_iff_differentiableAt_real.2 ⟨?_, ?_⟩)
  · have hdiff := (hchart.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero
    refine (hdiff.continuousAlternatingMap_apply_const (fun _ ↦ (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [ω.inChartAt_toRoughForm_eventuallyEq x hz] with w hw
    rw [hw, ContinuousAlternatingMap.smul_apply, dzForm_apply, smul_eq_mul, mul_one]
  · have hd := (ω.inChartAt_toRoughForm_eventuallyEq x hz).extDeriv_eq
    rw [← hω.inChartAt_mextDeriv_eq_extDeriv x (he.symm ▸ hz), hclosed,
      RoughForm.inChartAt_zero, Pi.zero_apply] at hd
    have h := (DFunLike.congr_fun hd ![(1 : ℂ), Complex.I]).symm
    rw [extDeriv_smul_dzForm_apply, mul_one, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      sub_eq_zero] at h
    simpa only [smul_eq_mul, mul_comm] using h.symm

end TauCeti.RiemannSurface.OneForm
