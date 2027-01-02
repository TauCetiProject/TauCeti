/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Annulus means of Riesz gas potentials

For a finite source measure and an exponent `0 < s < dim E`, the ratio of the annulus integrals
of the gas potential and its kernel tends to the total source mass. This describes the decay
of the potential in an averaged sense, including for sources of unbounded support.
The uniform bound on the rescaled annulus is
`integrableOn_toReal_gasKernel_sub_and_setIntegral_norm_le`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped Pointwise Topology

namespace TauCeti

variable {E : Type*}

/-- The annulus with inner radius `R` and outer radius `2 * R`. -/
private def gasAnnulus (E : Type*) [Norm E] (R : ℝ) : Set E :=
  (fun x : E ↦ ‖x‖) ⁻¹' Ioo R (2 * R)

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ}

private theorem smul_gasAnnulus_one {R : ℝ} (hR : 0 < R) :
    R • gasAnnulus E 1 = gasAnnulus E R := by
  simp only [gasAnnulus, smul_preimage_norm_Ioo hR.ne', Real.norm_of_nonneg hR.le, mul_one,
    mul_comm R 2]

section

variable [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : Measure E} [IsFiniteMeasureOnCompacts ρ]

omit [NormedSpace ℝ E] [OpensMeasurableSpace E] in
private theorem measure_gasAnnulus_ne_top (R : ℝ) : ρ (gasAnnulus E R) ≠ ⊤ :=
  measure_ne_top_of_subset subset_closure isCompact_closure_preimage_norm_Ioo.measure_ne_top

omit [NormedSpace ℝ E] in
private theorem continuousAt_setIntegral_annulus_toReal_gasKernel_sub (hs : 0 < s) :
    ContinuousAt (fun a : E ↦ ∫ x in gasAnnulus E 1, (gasKernel s (x - a)).toReal ∂ρ) 0 := by
  simp only [toReal_gasKernel_of_ne_zero hs.ne']
  have hK : IsCompact (closure (gasAnnulus E 1)) := isCompact_closure_preimage_norm_Ioo
  refine (continuousOn_setIntegral_of_isCompact_of_subset (A := ball (0 : E) 1) hK
    isClosed_closure.measurableSet subset_closure (measure_gasAnnulus_ne_top 1) ?_).continuousAt
    (ball_mem_nhds _ zero_lt_one)
  have hk : Continuous (fun p : E × E ↦ ‖p.2 - p.1‖) :=
    (continuous_snd.sub continuous_fst).norm
  refine (hk.continuousOn.rpow_const fun p hp ↦ Or.inl ?_).div_const s
  have ha := mem_ball_zero_iff.mp hp.1
  have hx : 1 ≤ ‖p.2‖ := (closure_preimage_norm_Ioo_subset hp.2).1
  exact ((sub_pos.mpr (ha.trans_le hx)).trans_le (norm_sub_norm_le p.2 p.1)).ne'

/-- The integral of the positive-exponent gas kernel over an open annulus with radii `0 < a < b`
is positive for a measure finite on compact sets and positive on nonempty open sets. -/
theorem setIntegral_annulus_toReal_gasKernel_pos [NontrivialTopology E] [ρ.IsOpenPosMeasure]
    (hs : 0 < s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < ∫ x in {x : E | a < ‖x‖ ∧ ‖x‖ < b}, (gasKernel s x).toReal ∂ρ := by
  let A := {x : E | a < ‖x‖ ∧ ‖x‖ < b}
  have hA : IsOpen A := isOpen_preimage_norm_Ioo
  have hset : ball (0 : E) b \ closedBall 0 a = A := by
    ext
    simp [A, and_comm]
  have hn : A.Nonempty := by
    rw [← hset]
    exact ball_sdiff_closedBall_nonempty_iff.mpr ⟨hab, ha.trans hab⟩
  have hI : IntegrableOn (fun x ↦ (gasKernel s x).toReal) A ρ := by
    simpa only [IntegrableOn, hset, zero_sub, norm_neg, toReal_gasKernel_of_ne_zero hs.ne'] using
      (integrableOn_annulus_norm_sub_rpow (mu := ρ) (-s) (0 : E) ha b).div_const s
  refine setIntegral_pos_of_ae_pos (hA.measure_pos ρ hn).ne' hI ?_
  filter_upwards [ae_restrict_mem hA.measurableSet] with y hy
  rw [toReal_gasKernel_of_ne_zero hs.ne']
  exact div_pos (Real.rpow_pos_of_pos (ha.trans hy.1) _) hs

end

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]

private theorem integral_integral_annulus_toReal_gasKernel_sub (hs : 0 < s)
    (hsd : s < finrank ℝ E) (μ : Measure E) [IsFiniteMeasure μ] {a : E → E}
    (ha : Measurable a) :
    (∫ x in gasAnnulus E 1, ∫ y, (gasKernel s (x - a y)).toReal ∂μ ∂ρ) =
      ∫ y, (∫ x in gasAnnulus E 1, (gasKernel s (x - a y)).toReal ∂ρ) ∂μ := by
  have hC := integrableOn_toReal_gasKernel_sub_and_setIntegral_norm_le hs hsd
    (measure_gasAnnulus_ne_top (E := E) (ρ := ρ) 1)
  generalize (_ + _) / s = C at hC
  have hf : Measurable (fun p : E × E ↦ (gasKernel s (p.2 - a p.1)).toReal) := by
    fun_prop
  have hm := hf.aestronglyMeasurable (μ := μ.prod (ρ.restrict (gasAnnulus E 1)))
  have hI := (integrable_norm_iff hm).mp
    (integrable_and_integral_prod_le hm.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const C) (ae_of_all _ fun y ↦ ⟨(hC (a y)).1.norm, (hC (a y)).2⟩)).1
  exact (integral_integral_swap hI).symm

private theorem tendsto_integral_setIntegral_annulus_toReal_gasKernel_sub (hs : 0 < s)
    (hsd : s < finrank ℝ E) (μ : Measure E) [IsFiniteMeasure μ] :
    Tendsto (fun R : ℝ ↦ ∫ y, (∫ x in gasAnnulus E 1,
      (gasKernel s (x - R⁻¹ • y)).toReal ∂ρ) ∂μ) atTop
      (𝓝 ((μ univ).toReal * ∫ x in gasAnnulus E 1, (gasKernel s x).toReal ∂ρ)) := by
  have hC := integrableOn_toReal_gasKernel_sub_and_setIntegral_norm_le hs hsd
    (measure_gasAnnulus_ne_top (E := E) (ρ := ρ) 1)
  generalize (_ + _) / s = C at hC
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (R : ℝ) y ↦ ∫ x in gasAnnulus E 1,
      (gasKernel s (x - R⁻¹ • y)).toReal ∂ρ)
    (f := fun _ ↦ ∫ x in gasAnnulus E 1, (gasKernel s x).toReal ∂ρ)
    (fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · simpa only [integral_const, measureReal_def, smul_eq_mul] using hlim
  · exact Eventually.of_forall fun R ↦
      ((show Measurable (fun p : E × E ↦ (gasKernel s (p.2 - R⁻¹ • p.1)).toReal) by
        fun_prop).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · exact Eventually.of_forall fun R ↦ ae_of_all _ fun y ↦
      (norm_integral_le_integral_norm _).trans (hC (R⁻¹ • y)).2
  · refine ae_of_all _ fun y ↦ ?_
    simpa only [sub_zero, Function.comp_def] using
      (continuousAt_setIntegral_annulus_toReal_gasKernel_sub (ρ := ρ) hs).tendsto.comp
        (by simpa only [zero_smul] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const y))

private theorem div_setIntegral_gasKernelPotential_gasAnnulus (hs : 0 < s) (hsd : s < finrank ℝ E)
    (μ : Measure E) [IsFiniteMeasure μ] {R : ℝ} (hR : 0 < R) :
    (∫ x in gasAnnulus E R, gasKernelPotential s μ x ∂ρ) /
      (∫ x in gasAnnulus E R, (gasKernel s x).toReal ∂ρ) =
      (∫ y, (∫ x in gasAnnulus E 1, (gasKernel s (x - R⁻¹ • y)).toReal ∂ρ) ∂μ) /
        (∫ x in gasAnnulus E 1, (gasKernel s x).toReal ∂ρ) := by
  rw [← mul_div_mul_left _ _ (by positivity : (R ^ finrank ℝ E)⁻¹ ≠ 0),
    ← smul_eq_mul (a := (R ^ finrank ℝ E)⁻¹), ← smul_eq_mul (a := (R ^ finrank ℝ E)⁻¹),
    ← smul_gasAnnulus_one hR, ← ρ.setIntegral_comp_smul_of_pos _ _ hR,
    ← ρ.setIntegral_comp_smul_of_pos _ _ hR]
  have hhom (x : E) : (gasKernel s (R • x)).toReal = R ^ (-s) * (gasKernel s x).toReal := by
    rw [toReal_gasKernel_smul hs.ne', Real.norm_of_nonneg hR.le]
  have hfactor (x y : E) :
      (gasKernel s (R • x - y)).toReal =
        R ^ (-s) * (gasKernel s (x - R⁻¹ • y)).toReal := by
    rw [← hhom, smul_sub, smul_inv_smul₀ hR.ne']
  simp_rw [gasKernelPotential_apply, hfactor, integral_const_mul, hhom,
    integral_const_mul]
  rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos hR _).ne',
    integral_integral_annulus_toReal_gasKernel_sub hs hsd μ (by fun_prop)]

/-- For `0 < s < dim E`, the ratio of the integrals of the gas potential and its kernel over
`{x | R < ‖x‖ ∧ ‖x‖ < 2 * R}` tends to the total source mass as `R → ∞`. The finite source
measure may have unbounded support. The same ratio is obtained using annulus means. -/
theorem tendsto_integral_annulus_gasPotential (hs : 0 < s) (hsd : s < finrank ℝ E)
    (μ : Measure E) [IsFiniteMeasure μ] :
    Tendsto (fun R : ℝ ↦
      (∫ x in {x : E | R < ‖x‖ ∧ ‖x‖ < 2 * R}, (gasPotential s μ x).toReal ∂ρ) /
        (∫ x in {x : E | R < ‖x‖ ∧ ‖x‖ < 2 * R}, (gasKernel s x).toReal ∂ρ)) atTop
      (𝓝 (μ univ).toReal) := by
  have : Nontrivial E := finrank_pos_iff.mp (by exact_mod_cast hs.trans hsd)
  have hden : 0 < ∫ x in gasAnnulus E 1, (gasKernel s x).toReal ∂ρ :=
    setIntegral_annulus_toReal_gasKernel_pos hs zero_lt_one (by norm_num)
  have hlim := tendsto_integral_setIntegral_annulus_toReal_gasKernel_sub (ρ := ρ) hs hsd μ
  have hlim := hlim.div_const (∫ x in gasAnnulus E 1, (gasKernel s x).toReal ∂ρ)
  rw [mul_div_cancel_right₀ _ hden.ne'] at hlim
  have hreal : (fun x ↦ (gasPotential s μ x).toReal) =ᵐ[ρ] gasKernelPotential s μ := by
    filter_upwards [ae_integrable_toReal_gasKernel_sub (ρ := ρ) (μ := μ) hsd (.inl hs),
      Measure.ae_measure_singleton_eq_zero (μ := ρ) μ] with x hx hx'
    rw [gasPotential_eq_coe_gasKernelPotential s μ x hx (fun _ ↦ hx'), EReal.toReal_coe]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simpa only [gasAnnulus, Ioo, preimage_ofPred_eq] using
    ((div_setIntegral_gasKernelPotential_gasAnnulus (ρ := ρ) hs hsd μ hR).symm.trans
      (congrArg (fun z : ℝ ↦ z / ∫ x in gasAnnulus E R, (gasKernel s x).toReal ∂ρ)
        (integral_congr_ae (ae_restrict_of_ae hreal.symm))))

-- A point source at the origin has ratio one at every positive radius.
example [Nontrivial E] (hs : 0 < s) {R : ℝ} (hR : 0 < R) :
    (∫ x in {x : E | R < ‖x‖ ∧ ‖x‖ < 2 * R}, (gasPotential s (Measure.dirac 0) x).toReal ∂ρ) /
      (∫ x in {x : E | R < ‖x‖ ∧ ‖x‖ < 2 * R}, (gasKernel s x).toReal ∂ρ) = 1 := by
  simp only [gasPotential_dirac, sub_zero]
  exact div_self (setIntegral_annulus_toReal_gasKernel_pos hs hR (by linarith)).ne'

end TauCeti
