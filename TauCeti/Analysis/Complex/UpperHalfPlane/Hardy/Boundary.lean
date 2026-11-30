/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.PoissonSlices
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Contraction
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Vertical traces of upper half-plane Hardy functions

At exponent two, weak compactness extracts a boundary function from the bounded family
of horizontal slices. The function is the Poisson integral of that boundary function.
Fatou's theorem gives its nontangential trace, and Poisson contraction and the lower
semicontinuity of the slice norm give equality of the Hardy and boundary norms.
-/

public section

open Complex Filter MeasureTheory Set Metric
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti

variable {p : ℝ≥0∞} {F : ℂ → ℂ} {f : ℝ → ℂ}

/-- A measurable almost-everywhere vertical trace of a Hardy function has norm at most
the Hardy norm. -/
theorem MemUpperHalfPlaneHardy.eLpNorm_le_of_ae_tendsto_slice (hF : MemUpperHalfPlaneHardy p F)
    (hf : AEStronglyMeasurable f)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    eLpNorm f p volume ≤ upperHalfPlaneHardyNorm p F := by
  let g (y x : ℝ) := if 0 < y then F (x + y * I) else 0
  have hg (y : ℝ) : AEStronglyMeasurable (g y) := by
    by_cases hy : 0 < y
    · have hc : Continuous (fun x : ℝ ↦ F (x + y * I)) :=
        hF.differentiableOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ by simpa using hy)
      simpa only [g, ite_eq_left hy] using hc.aestronglyMeasurable
    · simpa only [g, ite_eq_right hy] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℂ)))
  refine Lp.eLpNorm_le_of_ae_tendsto (f := g) (u := 𝓝[>] (0 : ℝ)) ?_ hg hf ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    simpa only [g, ite_eq_left hy'] using eLpNorm_le_upperHalfPlaneHardyNorm (F := F) p hy'
  · filter_upwards [hlim] with x hx
    apply hx.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [g, ite_eq_left (mem_Ioi.mp hy)]


open UpperHalfPlane (upperHalfPlaneSet)

private noncomputable abbrev L2Real := Lp ℂ 2 (volume : Measure ℝ)

private theorem memLp_poissonKernel_ofReal {z : ℂ} (hz : 0 < z.im) :
    MemLp (fun x : ℝ ↦ (upperHalfPlanePoissonKernel z x : ℂ)) 2 volume := by
  let k := upperHalfPlanePoissonKernel z
  have hk := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  let C := 2 * (1 + z.re ^ 2) * max z.im z.im⁻¹ / Real.pi
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hmax (x : ℝ) : k x ≤ C :=
    (upperHalfPlanePoissonKernel_le hz.le x).trans (div_le_self hC (by nlinarith [sq_nonneg x]))
  have hn (x : ℝ) : 0 ≤ k x := upperHalfPlanePoissonKernel_nonneg hz.le x
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (k x : ℂ)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hk.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  refine (hk.const_mul C).mono' (hm.norm.pow 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_of_nonneg (hn x), pow_two]
  exact mul_le_mul_of_nonneg_right (hmax x) (hn x)

private theorem innerSL_poissonKernel_apply {z : ℂ} (hz : 0 < z.im) (f : L2Real) :
    innerSL ℂ ((memLp_poissonKernel_ofReal hz).toLp _) f =
      upperHalfPlanePoissonIntegralFun f z := by
  rw [innerSL_apply_apply, L2.inner_def, upperHalfPlanePoissonIntegralFun_def]
  apply integral_congr_ae
  filter_upwards [(memLp_poissonKernel_ofReal hz).coeFn_toLp] with x hx
  rw [hx]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

/-- Every upper-half-plane Hardy function of exponent two is the Poisson integral of a
square-integrable boundary function. -/
theorem MemUpperHalfPlaneHardy.exists_eq_upperHalfPlanePoissonIntegralFun
    (hF : MemUpperHalfPlaneHardy 2 F) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      EqOn F (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet := by
  let t (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have ht (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have htlim : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let g (n : ℕ) (x : ℝ) := F (x + t n * I)
  have hLp (n : ℕ) : MemLp (g n) 2 volume := memLp_iff.mpr
    ((eLpNorm_le_upperHalfPlaneHardyNorm 2 (ht n)).trans_lt hF.upperHalfPlaneHardyNorm_lt_top)
  let u (n : ℕ) : L2Real := (hLp n).toLp _
  let C := (upperHalfPlaneHardyNorm 2 F).toReal
  have hu (n : ℕ) : u n ∈ closedBall (0 : L2Real) C := by
    rw [mem_closedBall, dist_zero_right, Lp.norm_toLp]
    exact ENNReal.toReal_mono hF.upperHalfPlaneHardyNorm_lt_top.ne
      (eLpNorm_le_upperHalfPlaneHardyNorm 2 (ht n))
  have hc := isCompact_toWeakSpace_closedBall
    (𝕜 := ℂ) (E := L2Real) (surjective_inclusionInDoubleDual_of_innerProductSpace)
    (0 : L2Real) C
  obtain ⟨_, ⟨f, -, rfl⟩, ψ, hψ, hweak⟩ := isSeqCompact_toWeakSpace_of_isCompact hc
    (x := fun n ↦ toWeakSpace ℂ L2Real (u n)) (fun n ↦ ⟨u n, hu n, rfl⟩)
  refine ⟨f, fun z hz ↦ ?_⟩
  have hzim : 0 < z.im := hz
  let L : L2Real →L[ℂ] ℂ := innerSL ℂ ((memLp_poissonKernel_ofReal hzim).toLp _)
  have hcont := WeakBilin.eval_continuous (topDualPairing ℂ L2Real).flip L
  have hpoisson : Tendsto (fun n ↦ upperHalfPlanePoissonIntegralFun (g (ψ n)) z)
      atTop (𝓝 (upperHalfPlanePoissonIntegralFun f z)) := by
    have hlim : Tendsto (fun n ↦ L (u (ψ n))) atTop (𝓝 (L f)) :=
      hcont.continuousAt.tendsto.comp hweak
    have hLf : L f = upperHalfPlanePoissonIntegralFun f z := innerSL_poissonKernel_apply hzim f
    rw [hLf] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [show L (u (ψ n)) = upperHalfPlanePoissonIntegralFun (u (ψ n)) z from
      innerSL_poissonKernel_apply hzim (u (ψ n))]
    exact upperHalfPlanePoissonIntegralFun_congr_ae ((hLp (ψ n)).coeFn_toLp) z
  have hshift : Tendsto (fun n ↦ z + (t (ψ n) : ℂ) * I) atTop (𝓝 z) := by
    have h := (((continuous_ofReal.tendsto 0).comp (htlim.comp hψ.tendsto_atTop)).mul_const I) |>
      Tendsto.const_add z
    simpa only [Function.comp_def, ofReal_zero, zero_mul, add_zero] using h
  have hFlim := (hF.differentiableOn.continuousOn.continuousAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).tendsto.comp hshift
  have hF' : MemUpperHalfPlaneHardy (ENNReal.ofReal (2 : ℝ)) F := by simpa using hF
  exact tendsto_nhds_unique hFlim (hpoisson.congr fun n ↦
    (hF'.eq_upperHalfPlanePoissonIntegralFun_slice (by norm_num) (ht (ψ n)) hz).symm)


private theorem upperHalfPlaneHardyNorm_eq_eLpNorm_of_poisson
    (hF : MemUpperHalfPlaneHardy 2 F) (hf : AEStronglyMeasurable f)
    (heq : EqOn F (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    upperHalfPlaneHardyNorm 2 F = eLpNorm f 2 volume := by
  refine le_antisymm (upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_)
    (hF.eLpNorm_le_of_ae_tendsto_slice hf hlim)
  have he : (fun x : ℝ ↦ F (x + y * I)) =
      fun x : ℝ ↦ upperHalfPlanePoissonIntegralFun f (x + y * I) := by
    ext x
    exact heq (by simpa using hy)
  rw [he]
  exact eLpNorm_upperHalfPlanePoissonIntegralFun_add_mul_I_le hf (by norm_num) hy

/-- Every `H²` function has square-integrable nontangential boundary values, is their
Poisson integral, and has the same norm as its boundary function. -/
theorem MemUpperHalfPlaneHardy.exists_boundary_L2
    (hF : MemUpperHalfPlaneHardy 2 F) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      EqOn F (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet ∧
      (∀ᵐ x : ℝ, ∀ α : ℝ, Tendsto F (nontangentialFilter α x) (𝓝 (f x))) ∧
      upperHalfPlaneHardyNorm 2 F = eLpNorm f 2 volume := by
  obtain ⟨f, hEq⟩ := hF.exists_eq_upperHalfPlanePoissonIntegralFun
  have hμ : upperHalfPlanePoissonMeasure ≤ volume := by
    rw [upperHalfPlanePoissonMeasure_eq_withDensity]
    refine (withDensity_mono (μ := volume) (g := 1) ?_).trans (withDensity_one (μ := volume)).le
    refine .of_forall fun x ↦ ENNReal.ofReal_le_one.mpr ?_
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  have hfi : Integrable f upperHalfPlanePoissonMeasure :=
    ((Lp.memLp f).mono_measure hμ).integrable (by norm_num)
  have hlim : ∀ᵐ x : ℝ, ∀ α : ℝ, Tendsto F (nontangentialFilter α x) (𝓝 (f x)) := by
    filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun hfi] with x hx
    intro α
    apply (hx α).congr'
    have hc : nontangentialCone α ⊤ x ∈ nontangentialFilter α x := by
      rw [nontangentialFilter_def]
      exact self_mem_nhdsWithin
    filter_upwards [hc] with z hz
    exact (hEq (mem_nontangentialCone.1 hz).1).symm
  have hv : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)) :=
    hlim.mono fun x hx ↦ tendsto_vertical_of_tendsto_nontangentialFilter zero_lt_one (hx 1)
  exact ⟨f, hEq, hlim, upperHalfPlaneHardyNorm_eq_eLpNorm_of_poisson hF
    (Lp.memLp f).aestronglyMeasurable hEq hv⟩

/-- Any measurable almost-everywhere vertical trace of an `H²` function reproduces it
by the Poisson integral. -/
theorem MemUpperHalfPlaneHardy.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice
    (hF : MemUpperHalfPlaneHardy 2 F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    F z = upperHalfPlanePoissonIntegralFun f z := by
  obtain ⟨g, hg, hnt, -⟩ := hF.exists_boundary_L2
  have he : (g : ℝ → ℂ) =ᵐ[volume] f := by
    filter_upwards [hnt, hlim] with x hx hf
    exact tendsto_nhds_unique
      (tendsto_vertical_of_tendsto_nontangentialFilter zero_lt_one (hx 1)) hf
  exact (hg hz).trans (upperHalfPlanePoissonIntegralFun_congr_ae he z)

/-- The `H²` norm is the quadratic norm of any measurable almost-everywhere vertical trace. -/
theorem MemUpperHalfPlaneHardy.upperHalfPlaneHardyNorm_eq_eLpNorm_of_ae_tendsto_slice
    (hF : MemUpperHalfPlaneHardy 2 F) (hf : AEStronglyMeasurable f)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    upperHalfPlaneHardyNorm 2 F = eLpNorm f 2 volume :=
  upperHalfPlaneHardyNorm_eq_eLpNorm_of_poisson hF hf
    (fun _ hz ↦ hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice hlim hz) hlim

end TauCeti
