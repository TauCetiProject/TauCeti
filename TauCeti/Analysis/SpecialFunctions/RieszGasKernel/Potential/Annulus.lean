/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

/-!
# Annulus means of Riesz gas potentials

For a finite source measure, the ratio of the annulus integrals of the positive-exponent
gas potential and its kernel tends to the total source mass. This describes the decay
of the potential in an averaged sense, including for sources of unbounded support.
The uniform bound on the rescaled annulus uses
`integrable_norm_sub_rpow_mul_norm_and_integral_le`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped Pointwise Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- The annulus with inner radius `R` and outer radius `2 * R`. -/
private def gasAnnulus (E : Type*) [Norm E] (R : ℝ) : Set E :=
  {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}

private theorem isOpen_gasAnnulus (R : ℝ) : IsOpen (gasAnnulus E R) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

private theorem gasAnnulus_one_subset_closedBall :
    gasAnnulus E 1 ⊆ closedBall (0 : E) 2 :=
  fun _ hx ↦ mem_closedBall_zero_iff.mpr (by simpa using hx.2.le)

variable [NormedSpace ℝ E] {s : ℝ}

private theorem smul_gasAnnulus_one {R : ℝ} (hR : 0 < R) :
    R • gasAnnulus E 1 = gasAnnulus E R := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
  simp only [gasAnnulus, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    inv_mul_lt_iff₀ hR, lt_inv_mul_iff₀ hR, mul_one, mul_comm R 2, mul_one]

private theorem toReal_gasKernel_smul_pos (hs : s ≠ 0) {R : ℝ} (hR : 0 < R) (x : E) :
    (gasKernel s (R • x)).toReal = R ^ (-s) * (gasKernel s x).toReal := by
  simp only [toReal_gasKernel_of_ne_zero hs, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  rw [Real.mul_rpow hR.le (norm_nonneg x), mul_div_assoc]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]

omit [BorelSpace E] in
private theorem isFiniteMeasure_restrict_gasAnnulus_one :
    IsFiniteMeasure (ρ.restrict (gasAnnulus E 1)) :=
  isFiniteMeasure_restrict.mpr ((measure_mono gasAnnulus_one_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : E) 2).measure_lt_top).ne

private theorem exists_setIntegral_toReal_gasKernel_sub_bound (hs : 0 < s)
    (hsd : s < finrank ℝ E) :
    ∃ C : ℝ, ∀ a : E,
      IntegrableOn (fun x ↦ (gasKernel s (x - a)).toReal) (gasAnnulus E 1) ρ ∧
      (∫ x in gasAnnulus E 1, ‖(gasKernel s (x - a)).toReal‖ ∂ρ) ≤ C := by
  let A := gasAnnulus E 1
  let χ : E → ℝ := A.indicator (fun _ ↦ 1)
  have hA : MeasurableSet A := (isOpen_gasAnnulus (E := E) 1).measurableSet
  have := isFiniteMeasure_restrict_gasAnnulus_one (ρ := ρ)
  have hχ : Integrable χ ρ :=
    (integrable_indicator_iff hA).mpr (integrable_const 1)
  have hχle : ∀ᵐ x ∂ρ, ‖χ x‖ ≤ 1 := ae_of_all _ fun _ ↦
    (norm_indicator_le_norm_self ..).trans_eq (norm_one (α := ℝ))
  refine ⟨((finrank ℝ E : ℝ) * ρ.real (ball (0 : E) 1) / (finrank ℝ E - s) +
    ∫ x, ‖χ x‖ ∂ρ) / s, fun a ↦ ?_⟩
  have h := integrable_norm_sub_rpow_mul_norm_and_integral_le hχ hχle
    (neg_nonpos.mpr hs.le) (neg_lt_neg hsd) a
  have hcut (x : E) : ‖a - x‖ ^ (-s) * ‖χ x‖ =
      A.indicator (fun y ↦ ‖y - a‖ ^ (-s)) x := by
    by_cases hx : x ∈ A <;> simp [χ, hx, norm_sub_rev a x]
  simp only [hcut] at h
  rw [integrable_indicator_iff hA, integral_indicator hA] at h
  have hn (x : E) : ‖(gasKernel s (x - a)).toReal‖ = ‖x - a‖ ^ (-s) / s := by
    rw [toReal_gasKernel_of_ne_zero hs.ne', Real.norm_of_nonneg (by positivity)]
  refine ⟨by simpa only [IntegrableOn, A, toReal_gasKernel_of_ne_zero hs.ne'] using
    h.1.div_const s, ?_⟩
  simp_rw [hn]
  rw [integral_div]
  simpa only [sub_eq_add_neg, one_mul] using div_le_div_of_nonneg_right h.2 hs.le

private theorem continuousAt_setIntegral_annulus_toReal_gasKernel_sub (hs : 0 < s) :
    ContinuousAt (fun a : E ↦ ∫ x in gasAnnulus E 1, (gasKernel s (x - a)).toReal ∂ρ) 0 := by
  have hA := (isOpen_gasAnnulus (E := E) 1).measurableSet
  have := isFiniteMeasure_restrict_gasAnnulus_one (ρ := ρ)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ) ^ (-s) / s)
  · refine Eventually.of_forall fun a ↦ ?_
    have hm := (measurable_gasKernel s).comp (measurable_id.sub_const a)
    exact hm.ereal_toReal.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds (0 : E) (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha
    filter_upwards [ae_restrict_mem hA] with x hx
    have hxa : 1 / 2 ≤ ‖x - a‖ := by
      have ha' := mem_ball_zero_iff.mp ha
      linarith [hx.1, norm_sub_norm_le x a]
    rw [Real.norm_eq_abs, toReal_gasKernel_of_ne_zero hs.ne', abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num) hxa
      (neg_nonpos.mpr hs.le)) hs.le
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem hA] with x hx
    simp only [toReal_gasKernel_of_ne_zero hs.ne']
    have h : ‖x - (0 : E)‖ ≠ 0 := by
      rw [sub_zero]
      exact (zero_lt_one.trans hx.1).ne'
    exact (((continuousAt_const.sub continuousAt_id).norm.rpow_const (Or.inl h)).div_const s)

/-- The integral of the positive-exponent gas kernel over the annulus with radii `R` and
`2 * R` is positive when `R > 0`. -/
theorem setIntegral_annulus_toReal_gasKernel_pos [Nontrivial E] (hs : 0 < s)
    {R : ℝ} (hR : 0 < R) :
    0 < ∫ x in {x : E | R < ‖x‖ ∧ ‖x‖ < 2 * R}, (gasKernel s x).toReal ∂ρ := by
  have hA := isOpen_gasAnnulus (E := E) R
  obtain ⟨x, hx⟩ := exists_norm_eq E (c := 3 * R / 2) (by positivity)
  have hn : (gasAnnulus E R).Nonempty := ⟨x, by
    simp only [gasAnnulus, mem_ofPred_eq, hx]
    constructor <;> linarith⟩
  have hset : ball (0 : E) (2 * R) \ closedBall 0 R = gasAnnulus E R := by
    ext
    simp [gasAnnulus, and_comm]
  have hI : IntegrableOn (fun x ↦ (gasKernel s x).toReal) (gasAnnulus E R) ρ := by
    simpa only [IntegrableOn, hset, zero_sub, norm_neg, toReal_gasKernel_of_ne_zero hs.ne'] using
      (integrableOn_annulus_norm_sub_rpow (mu := ρ) (-s) (0 : E) hR (2 * R)).div_const s
  refine (integral_pos_iff_support_of_nonneg
    (fun x ↦ by rw [toReal_gasKernel_of_ne_zero hs.ne']; positivity) hI).mpr ?_
  rw [Measure.restrict_apply' hA.measurableSet, inter_eq_right.mpr]
  · exact hA.measure_pos ρ hn
  · intro y hy
    rw [Function.mem_support, toReal_gasKernel_of_ne_zero hs.ne']
    exact (div_pos (Real.rpow_pos_of_pos (hR.trans hy.1) _) hs).ne'

private theorem integral_integral_annulus_toReal_gasKernel_sub (hs : 0 < s)
    (hsd : s < finrank ℝ E) (μ : Measure E) [IsFiniteMeasure μ] {a : E → E}
    (ha : Measurable a) :
    (∫ x in gasAnnulus E 1, ∫ y, (gasKernel s (x - a y)).toReal ∂μ ∂ρ) =
      ∫ y, (∫ x in gasAnnulus E 1, (gasKernel s (x - a y)).toReal ∂ρ) ∂μ := by
  obtain ⟨C, hC⟩ := exists_setIntegral_toReal_gasKernel_sub_bound (ρ := ρ) hs hsd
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
  obtain ⟨C, hC⟩ := exists_setIntegral_toReal_gasKernel_sub_bound (ρ := ρ) hs hsd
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
  have hfactor (x y : E) :
      (gasKernel s (R • x - y)).toReal =
        R ^ (-s) * (gasKernel s (x - R⁻¹ • y)).toReal := by
    rw [← toReal_gasKernel_smul_pos hs.ne' hR, smul_sub, smul_inv_smul₀ hR.ne']
  simp_rw [gasKernelPotential_apply, hfactor, integral_const_mul,
    toReal_gasKernel_smul_pos hs.ne' hR, integral_const_mul]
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
    setIntegral_annulus_toReal_gasKernel_pos hs zero_lt_one
  have hlim := tendsto_integral_setIntegral_annulus_toReal_gasKernel_sub (ρ := ρ) hs hsd μ
  have hlim := hlim.div_const (∫ x in gasAnnulus E 1, (gasKernel s x).toReal ∂ρ)
  rw [mul_div_cancel_right₀ _ hden.ne'] at hlim
  have hreal : (fun x ↦ (gasPotential s μ x).toReal) =ᵐ[ρ] gasKernelPotential s μ := by
    filter_upwards [ae_integrable_toReal_gasKernel_sub (ρ := ρ) (μ := μ) hsd (.inl hs),
      Measure.ae_measure_singleton_eq_zero (μ := ρ) μ] with x hx hx'
    rw [gasPotential_eq_coe_gasKernelPotential s μ x hx (fun _ ↦ hx'), EReal.toReal_coe]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simpa only [gasAnnulus] using
    ((div_setIntegral_gasKernelPotential_gasAnnulus (ρ := ρ) hs hsd μ hR).symm.trans
      (congrArg (fun z : ℝ ↦ z / ∫ x in gasAnnulus E R, (gasKernel s x).toReal ∂ρ)
        (integral_congr_ae (ae_restrict_of_ae hreal.symm))))

-- A point source at the origin has ratio one at every positive radius.
example [Nontrivial E] (hs : 0 < s) {R : ℝ} (hR : 0 < R) :
    (∫ x in {x : E | R < ‖x‖ ∧ ‖x‖ < 2 * R}, (gasPotential s (Measure.dirac 0) x).toReal ∂ρ) /
      (∫ x in {x : E | R < ‖x‖ ∧ ‖x‖ < 2 * R}, (gasKernel s x).toReal ∂ρ) = 1 := by
  simp only [gasPotential_dirac, sub_zero]
  exact div_self (setIntegral_annulus_toReal_gasKernel_pos hs hR).ne'

end TauCeti
