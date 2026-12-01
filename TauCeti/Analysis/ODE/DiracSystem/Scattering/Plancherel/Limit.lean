/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.BoundaryTransmission
import TauCeti.Analysis.ODE.DiracSystem.Scattering.HighFrequency
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The Dirac Plancherel inequality on the half-line

Let `q` be square-integrable on the positive half-line, let `a(∞, ·)` be its infinite-time
transmission coefficient on the open upper half-plane (`TauCeti.diracScatteringALimit`) and
`a(∞, x)` its boundary values on the real axis (`TauCeti.diracScatteringABoundary`).

## Main results

* `TauCeti.tendsto_ofReal_mul_integral_mul_diracScatteringRiccati_mul_I`: the logarithm
  `log a(∞, iy) = ∫₀^∞ q(s) r(s, iy) ds` vanishing at `i∞` satisfies
  `y log a(∞, iy) → (1/2) ∫₀^∞ |q|²` as `y → ∞`; its real part is
  `TauCeti.tendsto_mul_log_norm_diracScatteringALimit_mul_I`.
* `TauCeti.exists_log_norm_diracScatteringALimit_eq_upperHalfPlanePoissonIntegral`: the
  nonnegative harmonic function `log |a(∞, ·)|` is the Poisson integral `P[ν]` of a Poisson-finite
  measure `ν` of total mass `(π/2) ∫₀^∞ |q|²`, with no linear term, and the density of the
  absolutely continuous part of `ν` is `log |a(∞, x)|` almost everywhere.
* `TauCeti.integrable_log_norm_diracScatteringABoundary`,
  `TauCeti.integral_log_norm_diracScatteringABoundary_le`: hence the **non-linear Plancherel
  inequality**: `log |a(∞, ·)|` is integrable on `ℝ` and
  `∫_ℝ log |a(∞, x)| dx ≤ (π/2) ∫₀^∞ |q|²`.

## Implementation notes

For the high-frequency limit, `y ∫₀ᵀ q(s) r(s, iy) ds = y log a(T, iy)` tends to
`(1/2) ∫₀ᵀ |q|²` for each finite `T` (`TauCeti.tendsto_ofReal_mul_diracScatteringA_sub_one_mul_I`),
and by Cauchy–Schwarz with `‖r(·, iy)‖₂ ≤ ‖q‖₂ / y` the tails `y ∫_T^∞ q(s) r(s, iy) ds` are
bounded by `‖q‖_{L²(T, ∞)} ‖q‖₂` uniformly in `y > 0`, so the limits may be exchanged.

The Plancherel inequality then follows the representation of nonnegative harmonic functions:
`log |a(∞, ·)| = c Im + P[ν]`, the high-frequency limit forces `c = 0` and fixes `ν(ℝ)`, and
Fatou's theorem for `P[ν]` identifies the nontangential limit `log |a(∞, x)|` with the density of
`ν` with respect to Lebesgue measure, whose integral is at most `ν(ℝ)`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
* S. A. Denisov, *Continuous analogs of polynomials orthogonal on the unit circle and Krein
  systems*, Int. Math. Res. Surv. IMRS (2006), Art. ID 54517, Theorem 11.1: the corresponding
  asymptotics for Krein systems.
-/

public section

open Complex Filter MeasureTheory Set InnerProductSpace
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ENNReal Real Topology

namespace TauCeti

variable {q : ℝ → ℂ}

/-- Cauchy–Schwarz for the Riccati primitive over a part `s` of the positive half-line. -/
private theorem norm_setIntegral_mul_diracScatteringRiccati_le
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {s : Set ℝ} (hs : s ⊆ Ici 0) {z : ℂ}
    (hz : 0 < z.im) :
    ‖∫ u in s, q u * diracScatteringRiccati q u z‖ ≤
      lpNorm q 2 (volume.restrict s) * (lpNorm q 2 (volume.restrict (Ici 0)) / z.im) := by
  have hle : volume.restrict s ≤ volume.restrict (Ici 0) := Measure.restrict_mono hs le_rfl
  have hr := memLp_diracScatteringRiccati hq hz
  calc ‖∫ u in s, q u * diracScatteringRiccati q u z‖
      ≤ ∫ u in s, ‖q u‖ * ‖diracScatteringRiccati q u z‖ := by
        simpa only [norm_mul] using
          norm_integral_le_integral_norm (fun u ↦ q u * diracScatteringRiccati q u z)
    _ ≤ lpNorm q 2 (volume.restrict s) *
          lpNorm (fun u ↦ diracScatteringRiccati q u z) 2 (volume.restrict s) :=
        (hq.mono_measure hle).integral_norm_mul_norm_le_lpNorm_mul_lpNorm (hr.mono_measure hle)
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((lpNorm_mono_measure hr hle).trans (lpNorm_diracScatteringRiccati_le hq hz)) lpNorm_nonneg

/-- On a finite interval, `y ∫₀ᵀ q(s) r(s, iy) ds = y log a(T, iy)` tends to
`(1/2) ∫₀ᵀ |q|²`. -/
private theorem tendsto_ofReal_mul_intervalIntegral_mul_diracScatteringRiccati_mul_I
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * ∫ s in (0 : ℝ)..T, q s * diracScatteringRiccati q s (y * I))
      atTop (𝓝 (Complex.ofReal ((1 / 2) * ∫ s in (0 : ℝ)..T, ‖q s‖ ^ 2))) := by
  let P (y : ℝ) := ∫ s in (0 : ℝ)..T, q s * diracScatteringRiccati q s (y * I)
  have hqT : MemLp q 2 (volume.restrict (Icc 0 T)) :=
    hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hqi : IntegrableOn q (Icc 0 T) := hq.integrableOn_Icc_of_Ici one_le_two
  -- `P y → 0`, so eventually `log a(T, iy) = log (exp (P y)) = P y`
  have hP : Tendsto P atTop (𝓝 0) := by
    let C := lpNorm q 2 (volume.restrict (Ici (0 : ℝ)))
    have hb : Tendsto (fun y : ℝ ↦ C * (C / y)) atTop (𝓝 0) := by
      simpa only [mul_zero, id] using (tendsto_const_nhds.div_atTop tendsto_id).const_mul C
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy' : 0 < ((y : ℂ) * I).im := by simpa using hy
    have hsub : Ioc 0 T ⊆ Ici (0 : ℝ) := fun _ hs ↦ mem_Ici.2 hs.1.le
    have h := norm_setIntegral_mul_diracScatteringRiccati_le hq hsub hy'
    rw [mul_I_im, ofReal_re] at h
    simp only [P]
    rw [intervalIntegral.integral_of_le hT]
    exact h.trans (mul_le_mul_of_nonneg_right
      (lpNorm_mono_measure hq (Measure.restrict_mono hsub le_rfl))
      (div_nonneg lpNorm_nonneg hy.le))
  have hIm : ∀ᶠ y in atTop, (P y).im ∈ Ioo (-π) π :=
    ((continuous_im.tendsto 0).comp hP).eventually
      (Ioo_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))
  have hlog := Complex.tendsto_mul_log_one_add_of_tendsto
    (tendsto_ofReal_mul_diracScatteringA_sub_one_mul_I hqT hT)
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hIm] with y hy hy'
  rw [add_sub_cancel, diracScatteringA_eq_exp_integral_mul_riccati hqi hT (by simpa using hy),
    Complex.log_exp hy'.1 hy'.2.le]

/-- **High-frequency asymptotics of the infinite transmission coefficient.** For a potential
square-integrable on the positive half-line, `y` times the full Riccati primitive
`∫₀^∞ q(s) r(s, iy) ds`, the logarithm of `a(∞, iy)` vanishing at `i∞`, tends to
`(1/2) ∫₀^∞ |q|²` as `y → ∞`. -/
theorem tendsto_ofReal_mul_integral_mul_diracScatteringRiccati_mul_I
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * ∫ s in Ioi 0, q s * diracScatteringRiccati q s (y * I))
      atTop (𝓝 (Complex.ofReal ((1 / 2) * ∫ s in Ioi 0, ‖q s‖ ^ 2))) := by
  let C := lpNorm q 2 (volume.restrict (Ici (0 : ℝ)))
  have hsq : IntegrableOn (fun s ↦ ‖q s‖ ^ 2) (Ioi 0) :=
    IntegrableOn.mono_set (hq.integrable_norm_pow two_ne_zero) Ioi_subset_Ici_self
  -- the tails of the potential in `L²` tend to zero
  have htail : Tendsto (fun T : ℝ ↦ lpNorm q 2 (volume.restrict (Ioi T)) * C) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_integral_Ioi_zero (μ := volume) (f := fun s ↦ ‖q s‖ ^ 2) tendsto_id)).mul_const C
    rw [Real.sqrt_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [Function.comp_apply, id_eq, lpNorm_two_eq_sqrt_integral_norm_sq
      ((hq.mono_measure (Measure.restrict_mono (Ioi_subset_Ici hT) le_rfl)).aestronglyMeasurable)]
  -- uniformly in `y > 0`, the truncated primitives approximate the full one
  have hunif : TendstoUniformlyOnFilter
      (fun (T y : ℝ) ↦ (y : ℂ) * ∫ s in (0 : ℝ)..T, q s * diracScatteringRiccati q s (y * I))
      (fun y : ℝ ↦ (y : ℂ) * ∫ s in Ioi 0, q s * diracScatteringRiccati q s (y * I))
      atTop atTop := by
    refine ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mp
      (tendstoUniformlyOn_of_dist_le htail ?_)).mono_right
        (le_principal_iff.2 (Ioi_mem_atTop (0 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT y hy
    have hy' : 0 < ((y : ℂ) * I).im := by simpa using hy
    have hI := integrableOn_mul_diracScatteringRiccati hq hy'
    have h := norm_setIntegral_mul_diracScatteringRiccati_le hq (Ioi_subset_Ici hT) hy'
    rw [mul_I_im, ofReal_re] at h
    rw [dist_eq_norm, ← intervalIntegral.integral_interval_add_Ioi hI
      (hI.mono_set (Ioi_subset_Ioi hT)), mul_add, sub_add_cancel_left, norm_neg, norm_mul,
      norm_real, Real.norm_of_nonneg (mem_Ioi.mp hy).le]
    calc y * ‖∫ s in Ioi T, q s * diracScatteringRiccati q s (y * I)‖
        ≤ y * (lpNorm q 2 (volume.restrict (Ioi T)) * (C / y)) :=
          mul_le_mul_of_nonneg_left h (mem_Ioi.mp hy).le
      _ = _ := by field_simp [(mem_Ioi.mp hy).ne']
  have hlim : Tendsto (fun T : ℝ ↦ Complex.ofReal ((1 / 2) * ∫ s in (0 : ℝ)..T, ‖q s‖ ^ 2))
      atTop (𝓝 (Complex.ofReal ((1 / 2) * ∫ s in Ioi 0, ‖q s‖ ^ 2))) :=
    (continuous_ofReal.tendsto _).comp
      ((intervalIntegral_tendsto_integral_Ioi 0 hsq tendsto_id).const_mul _)
  refine hunif.tendsto_of_eventually_tendsto ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact tendsto_ofReal_mul_intervalIntegral_mul_diracScatteringRiccati_mul_I hq hT

/-- For a potential square-integrable on the positive half-line,
`y log |a(∞, iy)| → (1/2) ∫₀^∞ |q|²` as `y → ∞`. -/
theorem tendsto_mul_log_norm_diracScatteringALimit_mul_I
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Tendsto (fun y : ℝ ↦ y * Real.log ‖diracScatteringALimit q (y * I)‖) atTop
      (𝓝 ((1 / 2) * ∫ s in Ioi 0, ‖q s‖ ^ 2)) := by
  have h := (continuous_re.tendsto _).comp
    (tendsto_ofReal_mul_integral_mul_diracScatteringRiccati_mul_I hq)
  simpa only [Function.comp_def, re_ofReal_mul, ofReal_re, diracScatteringALimit_def,
    Complex.norm_exp, Real.log_exp] using h

/-- **The Poisson representation of `log |a(∞, ·)|`.** For a potential square-integrable on the
positive half-line, there is a Poisson-finite measure `ν` of total mass `(π/2) ∫₀^∞ |q|²` such
that `log |a(∞, z)| = P[ν](z)` on the open upper half-plane, and the density of `ν` with respect
to Lebesgue measure is the boundary logarithmic modulus `log |a(∞, x)|` almost everywhere. -/
theorem exists_log_norm_diracScatteringALimit_eq_upperHalfPlanePoissonIntegral
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    ∃ ν : Measure ℝ, IsPoissonFinite ν ∧
      ν univ = ENNReal.ofReal (π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2) ∧
      (∀ z ∈ upperHalfPlaneSet,
        Real.log ‖diracScatteringALimit q z‖ = upperHalfPlanePoissonIntegral ν z) ∧
      ∀ᵐ x, Real.log ‖diracScatteringABoundary q x‖ = (ν.rnDeriv volume x).toReal := by
  have hharm : HarmonicOnNhd (fun z ↦ Real.log ‖diracScatteringALimit q z‖) upperHalfPlaneSet :=
    fun z hz ↦ ((differentiableOn_diracScatteringALimit hq).analyticAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hz)).harmonicAt_log_norm
        (diracScatteringALimit_ne_zero q z)
  have hpos (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : 0 ≤ Real.log ‖diracScatteringALimit q z‖ :=
    Real.log_nonneg (one_le_norm_diracScatteringALimit (hq.locallyIntegrableOn one_le_two)
      (integrableOn_mul_diracScatteringRiccati hq hz) (le_of_lt hz))
  obtain ⟨c, ν, -, hν, hrep⟩ := exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hharm hpos
  have hlim := tendsto_mul_log_norm_diracScatteringALimit_mul_I hq
  -- the linear coefficient `c = lim log |a(∞, iy)| / y` vanishes
  have hc : c = 0 := by
    refine tendsto_nhds_unique (tendsto_div_of_eq_mul_im_add_upperHalfPlanePoissonIntegral hrep) ?_
    have h := hlim.mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply]
    field_simp
  subst hc
  simp only [zero_mul, zero_add] at hrep
  refine ⟨ν, hν, ?_, hrep, ?_⟩
  · -- the mass `ν(ℝ) = lim π y log |a(∞, iy)|`
    refine tendsto_nhds_unique
      (tendsto_ofReal_of_eq_mul_im_add_upperHalfPlanePoissonIntegral hν (c := 0) (by simpa)) ?_
    have h := (ENNReal.continuous_ofReal.tendsto _).comp (hlim.const_mul π)
    rw [← mul_assoc, mul_one_div] at h
    refine h.congr' (Eventually.of_forall fun y ↦ ?_)
    simp only [Function.comp_apply, mul_zero, zero_mul, sub_zero, mul_assoc]
  · -- Fatou's theorem identifies the boundary values with the density of `ν`
    filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral hν,
      ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq] with x hP hA
    have := nontangentialFilter_neBot one_pos x
    refine tendsto_nhds_unique ((hA.2 1).norm.log (norm_ne_zero_iff.2 hA.1)) ((hP 1).congr' ?_)
    filter_upwards [eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos] with z hz
    exact (hrep z hz.1).symm

/-- For a potential square-integrable on the positive half-line, the boundary logarithmic
modulus `log |a(∞, ·)|` of the infinite transmission coefficient is Lebesgue integrable. -/
theorem integrable_log_norm_diracScatteringABoundary (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    Integrable (fun x ↦ Real.log ‖diracScatteringABoundary q x‖) := by
  obtain ⟨ν, hν, hmass, -, hae⟩ :=
    exists_log_norm_diracScatteringALimit_eq_upperHalfPlanePoissonIntegral hq
  have := hν.isFiniteMeasureOnCompacts
  refine (integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv ν volume).aemeasurable
    ?_).congr (hae.mono fun x hx ↦ hx.symm)
  exact ne_top_of_le_ne_top (hmass ▸ ENNReal.ofReal_ne_top) Measure.lintegral_rnDeriv_le

/-- **The non-linear Plancherel inequality.** For a potential square-integrable on the positive
half-line, `∫_ℝ log |a(∞, x)| dx ≤ (π/2) ∫₀^∞ |q|²`. -/
theorem integral_log_norm_diracScatteringABoundary_le (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    ∫ x, Real.log ‖diracScatteringABoundary q x‖ ≤ π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2 := by
  obtain ⟨ν, hν, hmass, -, hae⟩ :=
    exists_log_norm_diracScatteringALimit_eq_upperHalfPlanePoissonIntegral hq
  have := hν.isFiniteMeasureOnCompacts
  rw [integral_congr_ae hae, integral_toReal (Measure.measurable_rnDeriv ν volume).aemeasurable
    (Measure.rnDeriv_lt_top ν volume)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hmass ▸ Measure.lintegral_rnDeriv_le)

end TauCeti
