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
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Fourier.Continuous

/-!
# Fourier representation of upper half-plane Hardy slices

For a Hardy function with a measurable quadratic boundary trace, each positive-height slice is
the convolution of the trace with the Poisson kernel at that height. So its Fourier transform is
the Fourier transform of the trace multiplied by the Fourier transform of the kernel, the
exponential `exp (-2π y |ξ|)`. These multipliers are bounded by one and tend to one as `y → 0⁺`,
which yields convergence to the boundary trace in the quadratic seminorm.

## References

* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022), Lemma 1.
* J. B. Garnett, *Bounded Analytic Functions*, revised first edition, Springer (2007), Chapter II.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

/-- Each positive slice of a Hardy function of exponent two with a square-integrable vertical
trace `f` is, in `L²`, the convolution of `f` with the Poisson kernel at that height. -/
theorem MemUpperHalfPlaneHardy.toLp_slice_eq_convolutionLp
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : MemLp f 2 volume)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {y : ℝ} (hy : 0 < y) :
    (hF.memLp_slice hy).toLp _ = convolutionLp (p := 2) ENNReal.ofNat_ne_top
      (upperHalfPlanePoissonKernel ((y : ℂ) * I)) volume (hf.toLp f) := by
  have hk := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel ((y : ℂ) * I)
  refine Lp.ext ((hF.memLp_slice hy).coeFn_toLp.trans ((EventuallyEq.of_eq ?_).trans
    (convolutionLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top hk hf).symm))
  rw [← upperHalfPlanePoissonIntegralFun_add_mul_I_eq_convolution]
  funext x
  exact hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice ENNReal.one_lt_two
    ENNReal.ofNat_ne_top hlim (add_mul_I_mem_upperHalfPlaneSet x hy)

/-- The Fourier transform of each positive Hardy slice is the boundary transform times
the Poisson exponential multiplier. Both Fourier transforms here are the `L²` transform. -/
theorem MemUpperHalfPlaneHardy.coeFn_fourier_slice_of_ae_tendsto
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : MemLp f 2 volume)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {y : ℝ} (hy : 0 < y) :
    ⇑(𝓕 ((hF.memLp_slice hy).toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) •
        (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  have hk := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel ((y : ℂ) * I)
  rw [hF.toLp_slice_eq_convolutionLp hf hlim hy]
  exact (coeFn_fourier_convolutionLp hk (hf.toLp f)).trans
    (.of_forall fun ξ ↦ by simp only [fourier_upperHalfPlanePoissonKernel_mul_I hy])

/-- An upper-half-plane Hardy function converges in the quadratic seminorm to any of its
measurable almost-everywhere vertical traces. -/
theorem MemUpperHalfPlaneHardy.tendsto_eLpNorm_sub_of_ae_tendsto_slice
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : AEStronglyMeasurable f)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ F (x + y * I) - f x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hLp : MemLp f 2 volume := memLp_iff.mpr
    ((hF.eLpNorm_le_of_ae_tendsto_slice hf hlim).trans_lt hF.upperHalfPlaneHardyNorm_lt_top)
  let k (y : ℝ) := upperHalfPlanePoissonKernel ((y : ℂ) * I)
  have hk (y : ℝ) : Integrable (k y) :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel _
  have hm (y : ℝ) : MemLp (𝓕 fun x ↦ (k y x : ℂ)) ∞ volume :=
    (eLpNorm_fourier_top_le _).trans_lt (memLp_one_iff_integrable.2 (hk y).ofReal).eLpNorm_lt_top
  -- The Poisson multipliers are bounded by one and tend to one, so they converge strongly to
  -- the identity. Pass to sequences to choose representatives of countably many symbols.
  have hconv : Tendsto (fun y ↦ Lp.fourierMultiplierCLM ℂ ((hm y).toLp _) (hLp.toLp f))
      (𝓝[>] 0) (𝓝 (hLp.toLp f)) := by
    refine tendsto_iff_seq_tendsto.2 fun s hs ↦
      Lp.tendsto_fourierMultiplierCLM_apply_self (C := 1) ?_ ?_ _
    · filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn
      filter_upwards [(hm (s n)).coeFn_toLp] with ξ hξ
      rw [hξ, fourier_upperHalfPlanePoissonKernel_mul_I hn, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      have : 0 < s n := hn
      positivity
    · filter_upwards [ae_all_iff.2 fun n ↦ (hm (s n)).coeFn_toLp] with ξ hξ
      simp only [hξ]
      have h0 : Tendsto (fun y : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ)) (𝓝[>] 0)
          (𝓝 1) := by
        have hc : Continuous fun y : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine (h0.comp hs).congr' ?_
      filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn
      exact (fourier_upperHalfPlanePoissonKernel_mul_I hn ξ).symm
  -- Each slice is the multiplier applied to the trace.
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hconv
  refine hconv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hT := congr($(convolutionLp_eq_fourierMultiplierCLM (F := ℂ) (hk y) (hm y).coeFn_toLp)
    (hLp.toLp f))
  rw [ContinuousLinearMap.coe_restrictScalars', ← hF.toLp_slice_eq_convolutionLp hLp hlim hy] at hT
  rw [← hT]
  exact eLpNorm_congr_ae ((hF.memLp_slice hy).coeFn_toLp.sub hLp.coeFn_toLp)

end TauCeti
