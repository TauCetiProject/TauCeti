/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Integrable
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.UniformLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Infinite-time transmission and reflection numerator of an integrable potential

For a potential `q` integrable on `[0, ∞)`, the Riccati product `q(s) r(s, z)` is integrable on
`(0, ∞)` at every `z` of the closed upper half-plane, since `|r(s, z)| < 1` there. Hence the
infinite-time transmission coefficient `a(∞, z) = exp(∫₀^∞ q r)` and the reflection numerator
`b(∞, z) = ρ(∞, z) a(∞, z)` are the limits of `a(t, z)` and `b(t, z)` on the whole closed
half-plane, real axis included:

* `TauCeti.tendsto_diracScatteringA_of_integrable`,
  `TauCeti.tendsto_diracScatteringB_of_integrable`: pointwise convergence;
* `TauCeti.eq_diracScatteringLimit_of_tendstoUniformlyOn`: every uniform limit of the pairs
  `(a(t, ·), b(t, ·))` on the closed half-plane, for instance the one of
  `TauCeti.exists_tendstoUniformlyOn_diracScattering`, is `(a(∞, ·), b(∞, ·))`;
* `TauCeti.tendstoUniformlyOn_diracScatteringA_of_integrable`,
  `TauCeti.tendstoUniformlyOn_diracScatteringB_of_integrable` and the error bound
  `TauCeti.norm_diracScatteringALimit_sub_add_norm_diracScatteringBLimit_sub_le_of_integrable`;
* `TauCeti.continuousOn_diracScatteringALimit_of_integrable`,
  `TauCeti.continuousOn_diracScatteringBLimit_of_integrable`: continuity on the closed
  half-plane;
* `TauCeti.diracScatteringABoundary_eq_of_integrable`: the boundary transmission is
  `a(∞, x)` at every real `x`, and the boundary value `ρ*(x) a(∞, x)` of `b(∞, ·)` is `b(∞, x)`
  (`TauCeti.upperHalfPlaneBoundaryFun_mul_diracScatteringABoundary_of_integrable`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

/-- The Riccati variable is continuous in time on `(0, ∞)` in the closed upper half-plane. -/
private theorem continuousOn_time_diracScatteringRiccati (hq : IntegrableOn q (Ici 0))
    (hz : 0 ≤ z.im) : ContinuousOn (fun s ↦ diracScatteringRiccati q s z) (Ioi 0) := by
  intro s hs
  have hsT : s < s + 1 := lt_add_one s
  have hT : (0 : ℝ) ≤ s + 1 := (le_of_lt hs).trans hsT.le
  have hc := (absolutelyContinuousOnInterval_diracScatteringRiccati
    (hq.mono_set Icc_subset_Ici_self) hT hz).continuousOn
  rw [uIcc_of_le hT] at hc
  exact (hc s ⟨le_of_lt hs, hsT.le⟩).continuousAt (mem_of_superset (Ioo_mem_nhds hs hsT)
    Ioo_subset_Icc_self) |>.continuousWithinAt

variable (hq : IntegrableOn q (Ici 0))
include hq

/-- For a potential integrable on `[0, ∞)` and `z` in the closed upper half-plane, the Riccati
product `q(s) r(s, z)` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_diracScatteringRiccati_of_integrable (hz : 0 ≤ z.im) :
    IntegrableOn (fun s ↦ q s * diracScatteringRiccati q s z) (Ioi 0) := by
  have hq' : IntegrableOn q (Ioi 0) := hq.mono_set Ioi_subset_Ici_self
  refine hq'.norm.mono' (hq'.aestronglyMeasurable.mul
    ((continuousOn_time_diracScatteringRiccati hq hz).aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_diracScatteringRiccati_lt_one (hq.mono_set Icc_subset_Ici_self) (le_of_lt hs) hz).le

/-- For a potential integrable on `[0, ∞)`, `a(t, z) → a(∞, z)` at every point of the closed
upper half-plane. -/
theorem tendsto_diracScatteringA_of_integrable (hz : 0 ≤ z.im) :
    Tendsto (fun t ↦ diracScatteringA q t z) atTop (𝓝 (diracScatteringALimit q z)) := by
  rw [diracScatteringALimit_def]
  refine ((continuous_exp.tendsto _).comp (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_mul_diracScatteringRiccati_of_integrable hq hz) tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (diracScatteringA_eq_exp_integral_mul_riccati (hq.mono_set Icc_subset_Ici_self) ht
    hz).symm

/-- For a potential integrable on `[0, ∞)`, `b(t, z) → b(∞, z)` at every point of the closed
upper half-plane. -/
theorem tendsto_diracScatteringB_of_integrable (hz : 0 ≤ z.im) :
    Tendsto (fun t ↦ diracScatteringB q t z) atTop (𝓝 (diracScatteringBLimit q z)) := by
  rw [funext (diracScatteringBLimit_def q)]
  refine ((tendsto_diracScatteringRho_of_integrable hq hz).mul
    (tendsto_diracScatteringA_of_integrable hq hz)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [diracScatteringRho_def, div_mul_cancel₀ _
    (diracScatteringA_ne_zero_of_im_nonneg (hq.mono_set Icc_subset_Ici_self) ht hz)]

/-- For a potential integrable on `[0, ∞)`, every uniform limit of `(a(t, ·), b(t, ·))` on the
closed upper half-plane, such as the one of `TauCeti.exists_tendstoUniformlyOn_diracScattering`,
is `(a(∞, ·), b(∞, ·))` there. -/
theorem eq_diracScatteringLimit_of_tendstoUniformlyOn {F : ℂ → ℂ × ℂ}
    (hF : TendstoUniformlyOn (fun (t : ℝ) (z : ℂ) ↦
      (diracScatteringA q t z, diracScatteringB q t z)) F atTop {z : ℂ | 0 ≤ z.im})
    (hz : 0 ≤ z.im) :
    F z = (diracScatteringALimit q z, diracScatteringBLimit q z) :=
  tendsto_nhds_unique (hF.tendsto_at hz)
    ((tendsto_diracScatteringA_of_integrable hq hz).prodMk_nhds
      (tendsto_diracScatteringB_of_integrable hq hz))

/-- For a potential integrable on `[0, ∞)`, the pairs `(a(t, ·), b(t, ·))` converge to
`(a(∞, ·), b(∞, ·))` uniformly on the closed upper half-plane. -/
theorem tendstoUniformlyOn_diracScattering_of_integrable :
    TendstoUniformlyOn (fun (t : ℝ) (z : ℂ) ↦ (diracScatteringA q t z, diracScatteringB q t z))
      (fun z ↦ (diracScatteringALimit q z, diracScatteringBLimit q z)) atTop
      {z : ℂ | 0 ≤ z.im} := by
  obtain ⟨F, hF, -⟩ := exists_tendstoUniformlyOn_diracScattering hq
  exact hF.congr_right fun _ hz ↦ eq_diracScatteringLimit_of_tendstoUniformlyOn hq hF hz

/-- For a potential integrable on `[0, ∞)`, `a(t, ·) → a(∞, ·)` uniformly on the closed upper
half-plane. -/
theorem tendstoUniformlyOn_diracScatteringA_of_integrable :
    TendstoUniformlyOn (fun t z ↦ diracScatteringA q t z) (diracScatteringALimit q) atTop
      {z : ℂ | 0 ≤ z.im} :=
  uniformContinuous_fst.comp_tendstoUniformlyOn
    (tendstoUniformlyOn_diracScattering_of_integrable hq)

/-- For a potential integrable on `[0, ∞)`, `b(t, ·) → b(∞, ·)` uniformly on the closed upper
half-plane. -/
theorem tendstoUniformlyOn_diracScatteringB_of_integrable :
    TendstoUniformlyOn (fun t z ↦ diracScatteringB q t z) (diracScatteringBLimit q) atTop
      {z : ℂ | 0 ≤ z.im} :=
  uniformContinuous_snd.comp_tendstoUniformlyOn
    (tendstoUniformlyOn_diracScattering_of_integrable hq)

/-- For a potential integrable on `[0, ∞)`, the error of the truncations is bounded by the
difference of the exponential potential masses:
`|a(∞, z) - a(t, z)| + |b(∞, z) - b(t, z)| ≤ exp ‖q‖₁ - exp ‖q 1_{[0, t]}‖₁`. -/
theorem norm_diracScatteringALimit_sub_add_norm_diracScatteringBLimit_sub_le_of_integrable
    {t : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracScatteringALimit q z - diracScatteringA q t z‖ +
        ‖diracScatteringBLimit q z - diracScatteringB q t z‖ ≤
      Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖) - Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) := by
  obtain ⟨F, hF, herr⟩ := exists_tendstoUniformlyOn_diracScattering hq
  have h := herr t z ht hz
  rw [eq_diracScatteringLimit_of_tendstoUniformlyOn hq hF hz] at h
  dsimp only at h
  rwa [norm_sub_rev, norm_sub_rev (diracScatteringB q t z)] at h

/-- For a potential integrable on `[0, ∞)`, `a(∞, ·)` is continuous on the closed upper
half-plane. -/
theorem continuousOn_diracScatteringALimit_of_integrable :
    ContinuousOn (diracScatteringALimit q) {z : ℂ | 0 ≤ z.im} := by
  refine (tendstoUniformlyOn_diracScatteringA_of_integrable hq).continuousOn
    (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine (differentiable_diracScatteringA ?_).continuous.continuousOn
  rw [uIcc_of_le ht]
  exact hq.mono_set Icc_subset_Ici_self

/-- For a potential integrable on `[0, ∞)`, `b(∞, ·)` is continuous on the closed upper
half-plane. -/
theorem continuousOn_diracScatteringBLimit_of_integrable :
    ContinuousOn (diracScatteringBLimit q) {z : ℂ | 0 ≤ z.im} := by
  refine (tendstoUniformlyOn_diracScatteringB_of_integrable hq).continuousOn
    (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine (differentiable_diracScatteringB ?_).continuous.continuousOn
  rw [uIcc_of_le ht]
  exact hq.mono_set Icc_subset_Ici_self

/-- For a potential integrable on `[0, ∞)`, the boundary transmission at every real `x` is
`a(∞, x) = lim a(t, x)`. -/
theorem diracScatteringABoundary_eq_of_integrable (x : ℝ) :
    diracScatteringABoundary q x = diracScatteringALimit q x := by
  have hc : ContinuousOn (fun z ↦ (diracScatteringALimit q z)⁻¹) {z : ℂ | 0 ≤ z.im} :=
    (continuousOn_diracScatteringALimit_of_integrable hq).inv₀
      fun z _ ↦ diracScatteringALimit_ne_zero q z
  rw [diracScatteringABoundary_def, upperHalfPlaneBoundaryFun_eq_of_continuousOn hc, inv_inv]

/-- For a potential integrable on `[0, ∞)`, the boundary value `ρ*(x) a(∞, x)` of `b(∞, ·)` is
`b(∞, x) = lim b(t, x)` at every real `x`. -/
theorem upperHalfPlaneBoundaryFun_mul_diracScatteringABoundary_of_integrable
    (x : ℝ) :
    upperHalfPlaneBoundaryFun (diracScatteringRhoLimit q) x * diracScatteringABoundary q x =
      diracScatteringBLimit q x := by
  rw [diracScatteringABoundary_eq_of_integrable hq, upperHalfPlaneBoundaryFun_eq_of_continuousOn
    (continuousOn_diracScatteringRhoLimit_of_integrable hq), diracScatteringBLimit_def]

end TauCeti
