/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Contraction
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Fourier
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Fourier representation of upper half-plane Hardy slices

For a Hardy function with a measurable quadratic boundary trace, the Fourier transform of
each positive-height slice is the Fourier transform of the trace multiplied by the Fourier
transform of the Poisson kernel at that height. Dominated convergence of these multipliers
yields convergence to the boundary trace in the quadratic seminorm.

## References

* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022), Lemma 1.
* J. B. Garnett, *Bounded Analytic Functions*, revised first edition, Springer (2007), Chapter II.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

/-- The Fourier transform of each positive Hardy slice is the boundary transform times
the Poisson exponential multiplier. Both Fourier transforms here are the `L²` transform. -/
theorem MemUpperHalfPlaneHardy.coeFn_fourier_slice_of_ae_tendsto
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : MemLp f 2 volume)
    (hlim : ∀ᵐ x : ℝ, Filter.Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {y : ℝ} (hy : 0 < y) :
    ⇑(𝓕 ((hF.memLp_slice hy).toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) •
        (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  let hs := hF.memLp_slice hy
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

private theorem tendsto_eLpNorm_poisson_exp_mul_sub
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun y : ℝ ↦ eLpNorm
      (fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) * v ξ - v ξ) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  let m (y ξ : ℝ) : ℂ := Real.exp (-(2 * Real.pi * y * |ξ|))
  let g (y ξ : ℝ) := m y ξ * v ξ
  have hm (y : ℝ) : Continuous (m y) := by unfold m; fun_prop
  refine tendsto_eLpNorm_sub_of_ae_tendsto (f := g) (m := volume) (C := 2) ENNReal.ofNat_ne_top
    (.of_forall fun y ↦ (hm y).aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable)
    (Lp.memLp v) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine .of_forall fun ξ ↦ ?_
    have hy' : 0 < y := mem_Ioi.mp hy
    have hm₁ : ‖m y ξ‖ ≤ 1 := by
      dsimp only [m]
      rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity)
    have hn : ‖g y ξ - v ξ‖ ≤ 2 * ‖v ξ‖ := by
      calc
        _ ≤ ‖g y ξ‖ + ‖v ξ‖ := norm_sub_le _ _
        _ ≤ _ := by
          dsimp only [g]
          rw [norm_mul, two_mul]
          exact add_le_add (mul_le_of_le_one_left (norm_nonneg (v ξ)) hm₁) le_rfl
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [← ofReal_norm (g y ξ - v ξ), ← ofReal_norm (v ξ), ENNReal.coe_ofNat]
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), htwo] using
      ENNReal.ofReal_le_ofReal hn
  · refine .of_forall fun ξ ↦ ?_
    have hc : Continuous (fun y ↦ g y ξ) := by unfold g m; fun_prop
    have hzero : g 0 ξ = v ξ := by simp [g, m]
    rw [← hzero]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem eLpNorm_poisson_exp_mul_sub_eq_slice_error
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : MemLp f 2 volume)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {y : ℝ} (hy : 0 < y) :
    let v := (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))
    eLpNorm (fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) * v ξ - v ξ) 2 volume =
      eLpNorm (fun x : ℝ ↦ F (x + y * I) - f x) 2 volume := by
  let v := (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))
  let hs := hF.memLp_slice hy
  let d := hs.toLp _ - hf.toLp f
  have hd : (d : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ F (x + y * I) - f x := by
    filter_upwards [Lp.coeFn_sub (hs.toLp _) (hf.toLp f), hs.coeFn_toLp, hf.coeFn_toLp]
      with x hx hxs hxf
    simpa only [d, Pi.sub_apply, hxs, hxf] using hx
  have hD : (⇑(𝓕 d : Lp ℂ 2 (volume : Measure ℝ))) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) * v ξ - v ξ := by
    rw [FourierTransform.fourier_sub]
    filter_upwards [Lp.coeFn_sub (𝓕 (hs.toLp _)) v,
      hF.coeFn_fourier_slice_of_ae_tendsto hf hlim hy] with ξ hsub hmul
    simpa only [Pi.sub_apply, hmul, smul_eq_mul] using hsub
  dsimp only
  rw [← eLpNorm_congr_ae hD, ← eLpNorm_congr_ae hd]
  have hnorm := Lp.norm_fourier_eq d
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  exact (ENNReal.toReal_eq_toReal_iff' (Lp.memLp _).eLpNorm_ne_top
    (Lp.memLp _).eLpNorm_ne_top).mp hnorm

/-- An upper-half-plane Hardy function converges in the quadratic seminorm to any of its
measurable almost-everywhere vertical traces. -/
theorem MemUpperHalfPlaneHardy.tendsto_eLpNorm_sub_of_ae_tendsto_slice
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : AEStronglyMeasurable f)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ F (x + y * I) - f x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hLp : MemLp f 2 volume := memLp_iff.mpr
    ((hF.eLpNorm_le_of_ae_tendsto_slice hf hlim).trans_lt hF.upperHalfPlaneHardyNorm_lt_top)
  refine (tendsto_eLpNorm_poisson_exp_mul_sub (𝓕 (hLp.toLp f))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact eLpNorm_poisson_exp_mul_sub_eq_slice_error hF hLp hlim (mem_Ioi.mp hy)

end TauCeti
