/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.PoissonSlices
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Contraction
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Covariance
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Vertical traces of upper half-plane Hardy functions

For an exponent `1 < p < ∞`, weak compactness in the reflexive space `L^p` extracts a boundary
function from the bounded family of horizontal slices. The function is the Poisson integral of
that boundary function, since the Poisson integral at a point is the Hölder pairing with the
Poisson kernel.
Fatou's theorem gives its nontangential trace, and Poisson contraction and the lower
semicontinuity of the slice norm give equality of the Hardy and boundary norms. Each positive
slice is then the convolution of the trace with a dilation of the Poisson kernel at `i`, so the
slices converge to the trace in `L^p`.

## References

* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022), Lemma 1.
* J. B. Garnett, *Bounded Analytic Functions*, revised first edition, Springer (2007), Chapter II.
-/

public section

open Complex Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TauCeti

variable {p : ℝ≥0∞} {F : ℂ → ℂ} {f : ℝ → ℂ}

/-- An almost-everywhere vertical trace of a Hardy function is almost everywhere strongly
measurable, as an almost-everywhere limit of continuous slices. -/
theorem MemUpperHalfPlaneHardy.aestronglyMeasurable_of_ae_tendsto_slice
    (hF : MemUpperHalfPlaneHardy p F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    AEStronglyMeasurable f := by
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (x : ℝ) ↦ F (x + ((n : ℝ) + 1)⁻¹ * I))
    (fun n ↦ (hF.continuous_slice (by positivity)).aestronglyMeasurable)
    (hlim.mono fun _ hx ↦ hx.comp ht)

/-- An almost-everywhere vertical trace of a Hardy function has norm at most the Hardy norm. -/
theorem MemUpperHalfPlaneHardy.eLpNorm_le_of_ae_tendsto_slice (hF : MemUpperHalfPlaneHardy p F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    eLpNorm f p volume ≤ upperHalfPlaneHardyNorm p F := by
  let g (y x : ℝ) := if 0 < y then F (x + y * I) else 0
  have hg (y : ℝ) : AEStronglyMeasurable (g y) := by
    by_cases hy : 0 < y
    · simpa only [g, ite_eq_left hy] using (hF.continuous_slice hy).aestronglyMeasurable
    · simpa only [g, ite_eq_right hy] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℂ)))
  refine Lp.eLpNorm_le_of_ae_tendsto (f := g) (u := 𝓝[>] (0 : ℝ)) ?_ hg
    (hF.aestronglyMeasurable_of_ae_tendsto_slice hlim) ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    simpa only [g, ite_eq_left hy'] using eLpNorm_le_upperHalfPlaneHardyNorm (F := F) p hy'
  · filter_upwards [hlim] with x hx
    apply hx.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [g, ite_eq_left (mem_Ioi.mp hy)]

/-- An almost-everywhere vertical trace of a Hardy function of exponent `p` lies in `L^p`. -/
theorem MemUpperHalfPlaneHardy.memLp_of_ae_tendsto_slice (hF : MemUpperHalfPlaneHardy p F)
    (hp : p ≠ 0) (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    MemLp f p volume :=
  (memLp_iff_eLpNorm_of_ne_zero hp).mpr ((hF.eLpNorm_le_of_ae_tendsto_slice hlim).trans_lt
    hF.upperHalfPlaneHardyNorm_lt_top)

open _root_.UpperHalfPlane (upperHalfPlaneSet)

/-- For `1 < p < ∞`, every upper-half-plane Hardy function of exponent `p` is the Poisson
integral of a boundary function in `L^p`. -/
theorem MemUpperHalfPlaneHardy.exists_eqOn_upperHalfPlanePoissonIntegralFun
    (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ f : Lp ℂ p (volume : Measure ℝ),
      EqOn F (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let t (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have ht (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have htlim : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let g (n : ℕ) (x : ℝ) := F (x + t n * I)
  have hLp (n : ℕ) : MemLp (g n) p volume := hF.memLp_slice (zero_lt_one.trans hp).ne' (ht n)
  let u (n : ℕ) : Lp ℂ p (volume : Measure ℝ) := (hLp n).toLp _
  let C := (upperHalfPlaneHardyNorm p F).toReal
  have hu (n : ℕ) : u n ∈ closedBall 0 C := by
    rw [mem_closedBall, dist_zero_right, Lp.norm_toLp]
    exact ENNReal.toReal_mono hF.upperHalfPlaneHardyNorm_lt_top.ne
      (eLpNorm_le_upperHalfPlaneHardyNorm p (ht n))
  have hc := isCompact_toWeakSpace_closedBall (𝕜 := ℂ)
    (Lp.surjective_inclusionInDoubleDual (E := ℂ) (μ := (volume : Measure ℝ)) hp hp_top) 0 C
  obtain ⟨_, ⟨f, -, rfl⟩, ψ, hψ, hweak⟩ := isSeqCompact_toWeakSpace_of_isCompact hc
    (x := fun n ↦ toWeakSpace ℂ _ (u n)) (fun n ↦ ⟨u n, hu n, rfl⟩)
  refine ⟨f, fun z hz ↦ ?_⟩
  have hzim : 0 < z.im := hz
  -- Pairing with the Poisson kernel is a weakly continuous functional.
  let L := (ContinuousLinearMap.mul ℂ ℂ).lpPairing (volume : Measure ℝ) p.conjExponent p
    ((memLp_upperHalfPlanePoissonKernel_ofReal hzim Fact.out).toLp _)
  have hcont :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ (Lp ℂ p (volume : Measure ℝ))) L
  have hpoisson : Tendsto (fun n ↦ upperHalfPlanePoissonIntegralFun (g (ψ n)) z)
      atTop (𝓝 (upperHalfPlanePoissonIntegralFun f z)) := by
    have hlim : Tendsto (fun n ↦ L (u (ψ n))) atTop (𝓝 (L f)) :=
      hcont.continuousAt.tendsto.comp hweak
    rw [lpPairing_upperHalfPlanePoissonKernel hzim f] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [lpPairing_upperHalfPlanePoissonKernel hzim (u (ψ n))]
    exact upperHalfPlanePoissonIntegralFun_congr_ae ((hLp (ψ n)).coeFn_toLp) z
  have hshift : Tendsto (fun n ↦ z + (t (ψ n) : ℂ) * I) atTop (𝓝 z) := by
    have h := (((continuous_ofReal.tendsto 0).comp (htlim.comp hψ.tendsto_atTop)).mul_const I) |>
      Tendsto.const_add z
    simpa only [Function.comp_def, ofReal_zero, zero_mul, add_zero] using h
  have hFlim := (hF.differentiableOn.continuousOn.continuousAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).tendsto.comp hshift
  have hF' : MemUpperHalfPlaneHardy (ENNReal.ofReal p.toReal) F := by
    rwa [ENNReal.ofReal_toReal hp_top]
  exact tendsto_nhds_unique hFlim (hpoisson.congr fun n ↦
    (hF'.eq_upperHalfPlanePoissonIntegralFun_slice
      (ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top) (ht (ψ n)) hz).symm)

private theorem upperHalfPlaneHardyNorm_eq_eLpNorm_of_poisson
    (hF : MemUpperHalfPlaneHardy p F) (hp : 1 ≤ p)
    (heq : EqOn F (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    upperHalfPlaneHardyNorm p F = eLpNorm f p volume := by
  refine le_antisymm (upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_)
    (hF.eLpNorm_le_of_ae_tendsto_slice hlim)
  have he : (fun x : ℝ ↦ F (x + y * I)) =
      fun x : ℝ ↦ upperHalfPlanePoissonIntegralFun f (x + y * I) := by
    ext x
    exact heq (add_mul_I_mem_upperHalfPlaneSet x hy)
  rw [he]
  exact eLpNorm_upperHalfPlanePoissonIntegralFun_add_mul_I_le
    (hF.aestronglyMeasurable_of_ae_tendsto_slice hlim) hp hy

namespace MemUpperHalfPlaneHardy

/-- For `1 < p < ∞`, every `H^p` function has nontangential boundary values in `L^p`, is their
Poisson integral, and has the same norm as its boundary function. -/
theorem exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter
    (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ f : Lp ℂ p (volume : Measure ℝ),
      EqOn F (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet ∧
      (∀ᵐ x : ℝ, ∀ α : ℝ, Tendsto F (nontangentialFilter α x) (𝓝 (f x))) ∧
      upperHalfPlaneHardyNorm p F = eLpNorm f p volume := by
  obtain ⟨f, hEq⟩ := hF.exists_eqOn_upperHalfPlanePoissonIntegralFun hp hp_top
  have hfi : Integrable f upperHalfPlanePoissonMeasure :=
    ((Lp.memLp f).mono_measure upperHalfPlanePoissonMeasure_le_volume).integrable hp.le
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
  exact ⟨f, hEq, hlim, upperHalfPlaneHardyNorm_eq_eLpNorm_of_poisson hF hp.le hEq hv⟩

/-- For `1 < p < ∞`, any almost-everywhere vertical trace of an `H^p` function
reproduces it by the Poisson integral. -/
theorem eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice
    (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    F z = upperHalfPlanePoissonIntegralFun f z := by
  obtain ⟨g, hg, hnt, -⟩ :=
    hF.exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter hp hp_top
  have he : (g : ℝ → ℂ) =ᵐ[volume] f := by
    filter_upwards [hnt, hlim] with x hx hf
    exact tendsto_nhds_unique
      (tendsto_vertical_of_tendsto_nontangentialFilter zero_lt_one (hx 1)) hf
  exact (hg hz).trans (upperHalfPlanePoissonIntegralFun_congr_ae he z)

/-- For `1 < p < ∞`, the `H^p` norm is the `L^p` norm of any almost-everywhere vertical
trace. -/
theorem upperHalfPlaneHardyNorm_eq_eLpNorm_of_ae_tendsto_slice
    (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    upperHalfPlaneHardyNorm p F = eLpNorm f p volume :=
  upperHalfPlaneHardyNorm_eq_eLpNorm_of_poisson hF hp.le
    (fun _ hz ↦ hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice hp hp_top hlim hz) hlim

/-- For `1 < p < ∞`, each positive slice of an `H^p` function with an `L^p` vertical trace `f`
is, in `L^p`, the convolution of `f` with the Poisson kernel at that height. -/
theorem toLp_slice_eq_convolutionLp [Fact (1 ≤ p)] (hF : MemUpperHalfPlaneHardy p F)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p volume)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {y : ℝ} (hy : 0 < y) :
    (hF.memLp_slice (zero_lt_one.trans hp).ne' hy).toLp _ = convolutionLp hp_top
      (upperHalfPlanePoissonKernel ((y : ℂ) * I)) volume (hf.toLp f) := by
  have hk := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel ((y : ℂ) * I)
  refine Lp.ext ((hF.memLp_slice (zero_lt_one.trans hp).ne' hy).coeFn_toLp.trans
    ((EventuallyEq.of_eq ?_).trans
      (convolutionLp_ae_eq_convolution hp_top hk hf).symm))
  rw [← upperHalfPlanePoissonIntegralFun_add_mul_I_eq_convolution]
  funext x
  exact hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice hp hp_top hlim
    (add_mul_I_mem_upperHalfPlaneSet x hy)

/-- For `1 < p < ∞`, the positive slices of an `H^p` function converge in `L^p` to any
almost-everywhere vertical trace. -/
theorem tendsto_eLpNorm_sub_of_ae_tendsto_slice
    (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ F (x + y * I) - f x) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hLp : MemLp f p volume := hF.memLp_of_ae_tendsto_slice (zero_lt_one.trans hp).ne' hlim
  -- The Poisson kernels at height `y` are the dilations of the kernel at `i`, which has mass one.
  have hconv := tendsto_convolutionLp_comp_inv_smul (μ := volume) hp_top
    (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel I) (hLp.toLp f)
  rw [integral_upperHalfPlanePoissonKernel (by simp), one_smul,
    Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hconv
  refine hconv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hk : (fun x : ℝ ↦ (y ^ Module.finrank ℝ ℝ)⁻¹ • upperHalfPlanePoissonKernel I (y⁻¹ • x)) =
      upperHalfPlanePoissonKernel ((y : ℂ) * I) := by
    funext x
    rw [Module.finrank_self, pow_one, smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul x y,
      upperHalfPlanePoissonKernel_div I hy.ne', inv_mul_cancel_left₀ hy.ne']
  rw [hk, ← hF.toLp_slice_eq_convolutionLp hp hp_top hLp hlim hy]
  exact eLpNorm_congr_ae
    ((hF.memLp_slice (zero_lt_one.trans hp).ne' hy).coeFn_toLp.sub hLp.coeFn_toLp)

end MemUpperHalfPlaneHardy

end TauCeti
