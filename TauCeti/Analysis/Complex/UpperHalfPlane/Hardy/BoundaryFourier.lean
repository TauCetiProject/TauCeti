/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary
public import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Contraction
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Fourier representation of upper half-plane Hardy slices

For a Hardy function with a measurable quadratic boundary trace, the Fourier transform of
each positive-height slice is the Fourier transform of the trace multiplied by the Fourier
transform of the Poisson kernel at that height. Dominated convergence of these multipliers
yields convergence to the boundary trace in the quadratic seminorm.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

/-- The Fourier multiplier of the Poisson kernel at height `y` is the two-sided
exponential with rate `2 π y`. -/
theorem fourier_upperHalfPlanePoissonKernel_mul_I {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (upperHalfPlanePoissonKernel ((y : ℂ) * I) x : ℂ)) ξ =
      (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) := by
  let γ : ℝ≥0 := y.toNNReal
  have hγ : γ ≠ 0 := (Real.toNNReal_pos.mpr hy).ne'
  have hk (x : ℝ) : upperHalfPlanePoissonKernel ((y : ℂ) * I) x =
      ProbabilityTheory.cauchyPDFReal 0 γ x := by
    have h := upperHalfPlanePoissonKernel_add_mul_I_eq_cauchyPDFReal hy.le 0 x
    simpa only [γ, ofReal_zero, zero_add, sub_zero] using h
  have hfreq : |(-2 * Real.pi * ξ : ℝ)| = 2 * Real.pi * |ξ| := by
    rw [abs_mul, abs_of_neg (by linarith [Real.pi_pos] : -2 * Real.pi < 0)]
    ring
  have hψ := Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ (-2 * Real.pi * ξ)
  rw [hfreq] at hψ
  have hγy : (γ : ℝ) = y := Real.coe_toNNReal y hy.le
  rw [hγy] at hψ
  have hexp : -(y * (2 * Real.pi * |ξ|)) = -(2 * Real.pi * y * |ξ|) := by ring
  rw [hexp] at hψ
  rw [Real.fourier_real_eq_integral_exp_smul, ← hψ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hk, smul_eq_mul]
  have he : ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I =
      ((-2 * Real.pi * ξ : ℝ) : ℂ) * x * I := by
    push_cast
    ring
  rw [he]

/-- The Fourier transform of each positive Hardy slice is the boundary transform times
the Poisson exponential multiplier. Both Fourier transforms here are the `L²` transform. -/
theorem MemUpperHalfPlaneHardy.coeFn_fourier_slice_of_ae_tendsto
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : MemLp f 2 volume)
    (hlim : ∀ᵐ x : ℝ, Filter.Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {y : ℝ} (hy : 0 < y)
    (hs : MemLp (fun x : ℝ ↦ F (x + y * I)) 2 volume) :
    ⇑(𝓕 (hs.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) •
        (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  let k := upperHalfPlanePoissonKernel ((y : ℂ) * I)
  have hk : Integrable k := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel _
  have hc := convolutionLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top hk hf
  have he : convolutionLp (p := 2) ENNReal.ofNat_ne_top k volume (hf.toLp f) = hs.toLp _ := by
    apply Lp.ext
    refine hc.trans ((Filter.EventuallyEq.of_eq ?_).trans hs.coeFn_toLp.symm)
    rw [← upperHalfPlanePoissonIntegralFun_add_mul_I_eq_convolution]
    funext x
    exact (hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice hlim
      (z := (x : ℂ) + y * I) (by simpa using hy)).symm
  rw [← he]
  have h := coeFn_fourier_convolutionLp hk (hf.toLp f)
  exact h.trans (.of_forall fun ξ ↦ by simp only [k, fourier_upperHalfPlanePoissonKernel_mul_I hy])

/-- An upper-half-plane Hardy function converges in the quadratic seminorm to any of its
square-integrable almost-everywhere vertical traces. -/
theorem MemUpperHalfPlaneHardy.tendsto_eLpNorm_sub_of_ae_tendsto_slice
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : MemLp f 2 volume)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ F (x + y * I) - f x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  let v := (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))
  let m (y ξ : ℝ) : ℂ := Real.exp (-(2 * Real.pi * y * |ξ|))
  let g (y ξ : ℝ) := m y ξ * v ξ
  have hm (y : ℝ) : Continuous (m y) := by unfold m; fun_prop
  have hden : Tendsto (fun y : ℝ ↦ eLpNorm (g y - ⇑v) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (C := 2) ENNReal.ofNat_ne_top
      (.of_forall fun y ↦ (hm y).aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable)
      (Lp.memLp v) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine .of_forall fun ξ ↦ ?_
      have hy' : 0 < y := hy
      have hm₁ : ‖m y ξ‖ ≤ 1 := by
        rw [show m y ξ = (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) from rfl,
          norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (by positivity)
      have hn : ‖g y ξ - v ξ‖ ≤ 2 * ‖v ξ‖ := by
        calc
          _ ≤ ‖g y ξ‖ + ‖v ξ‖ := norm_sub_le _ _
          _ ≤ _ := by
            rw [show g y ξ = m y ξ * v ξ from rfl, norm_mul, two_mul]
            have hh : ‖m y ξ‖ * ‖v ξ‖ ≤ ‖v ξ‖ :=
              mul_le_of_le_one_left (norm_nonneg (v ξ)) hm₁
            linarith
      have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      rw [← ofReal_norm (g y ξ - v ξ), ← ofReal_norm (v ξ), ENNReal.coe_ofNat]
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), htwo] using
        ENNReal.ofReal_le_ofReal hn
    · refine .of_forall fun ξ ↦ ?_
      have hc : Continuous (fun y ↦ g y ξ) := by unfold g m; fun_prop
      have hzero : g 0 ξ = v ξ := by simp [g, m]
      rw [← hzero]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq (y : ℝ) (hy : 0 < y) :
      eLpNorm (g y - ⇑v) 2 volume = eLpNorm (fun x : ℝ ↦ F (x + y * I) - f x) 2 volume := by
    have hs : MemLp (fun x : ℝ ↦ F (x + y * I)) 2 volume :=
      memLp_iff.mpr ((eLpNorm_le_upperHalfPlaneHardyNorm 2 hy).trans_lt
        hF.upperHalfPlaneHardyNorm_lt_top)
    let d := hs.toLp _ - hf.toLp f
    have hd : (d : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ F (x + y * I) - f x := by
      filter_upwards [Lp.coeFn_sub (hs.toLp _) (hf.toLp f), hs.coeFn_toLp, hf.coeFn_toLp]
        with x hx hxs hxf
      simpa only [d, Pi.sub_apply, hxs, hxf] using hx
    have hD : (⇑(𝓕 d : Lp ℂ 2 (volume : Measure ℝ))) =ᵐ[volume] g y - ⇑v := by
      rw [FourierTransform.fourier_sub]
      filter_upwards [Lp.coeFn_sub (𝓕 (hs.toLp _)) v,
        hF.coeFn_fourier_slice_of_ae_tendsto hf hlim hy hs] with ξ hsub hmul
      simpa only [Pi.sub_apply, hmul, g, m, smul_eq_mul] using hsub
    rw [← eLpNorm_congr_ae hD, ← eLpNorm_congr_ae hd]
    have hnorm := Lp.norm_fourier_eq d
    rw [Lp.norm_def, Lp.norm_def] at hnorm
    exact (ENNReal.toReal_eq_toReal_iff' (Lp.memLp _).eLpNorm_ne_top
      (Lp.memLp _).eLpNorm_ne_top).mp hnorm
  refine hden.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact heq y (mem_Ioi.mp hy)

end TauCeti
