/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mass functions and Laplace integration by parts

The mass function of a measure on `ℝ≥0` is its mass below a real threshold, extended by zero
to negative thresholds. For locally finite measures it is nonnegative, nondecreasing and
measurable. Integrability of a single exponential kernel implies local finiteness; the measure
need not have finite total mass.

The main result transfers the Laplace transform from the measure to its mass function:
`laplaceTransform μ t = t * ∫ v in Ioi 0, massFunction μ v * exp (-(t * v))`.
The weighted mass function is integrable whenever the original kernel is integrable and `t > 0`.
This is the integration-by-parts formula used to compare Laplace asymptotics with growth of
cumulative masses, including renewal measures.

The formula follows J. Korevaar, *Tauberian Theory: A Century of Developments* (2004),
§IV.7, equation (7.2), by integrating the exponential over the region `p ≤ v` and using Fubini.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- The cumulative mass of a measure on `ℝ≥0`, viewed as a function on `ℝ`. Negative thresholds
give zero. An infinite mass also gives zero by the convention for `Measure.real`; local
finiteness prevents this at nonnegative thresholds. -/
def massFunction (μ : Measure ℝ≥0) (x : ℝ) : ℝ :=
  μ.real {p : ℝ≥0 | (p : ℝ) ≤ x}

/-- The defining formula for the mass function at a real threshold. -/
theorem massFunction_def (μ : Measure ℝ≥0) (x : ℝ) :
    massFunction μ x = μ.real {p : ℝ≥0 | (p : ℝ) ≤ x} :=
  (rfl)

/-- The mass function at a nonnegative threshold is the mass of the corresponding closed
initial interval. -/
@[simp]
theorem massFunction_coe (μ : Measure ℝ≥0) (x : ℝ≥0) :
    massFunction μ x = μ.real (Iic x) := by
  simp [massFunction, Iic]

/-- The mass function vanishes at negative thresholds. -/
@[simp]
theorem massFunction_of_neg (μ : Measure ℝ≥0) {x : ℝ} (hx : x < 0) :
    massFunction μ x = 0 := by
  have he : {p : ℝ≥0 | (p : ℝ) ≤ x} = ∅ := by
    ext p
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact not_le.mpr (hx.trans_le p.coe_nonneg)
  simp [massFunction, he]

/-- Cumulative masses are nonnegative, including under the total real-mass convention. -/
theorem massFunction_nonneg (μ : Measure ℝ≥0) (x : ℝ) : 0 ≤ massFunction μ x :=
  measureReal_nonneg

/-- The zero measure has identically zero mass function. -/
@[simp]
theorem massFunction_zero_measure (x : ℝ) : massFunction 0 x = 0 := by
  simp [massFunction]

/-- A point mass contributes its mass at and above its location, including the endpoint. -/
@[simp]
theorem massFunction_dirac (p : ℝ≥0) (x : ℝ) :
    massFunction (Measure.dirac p) x = if (p : ℝ) ≤ x then 1 else 0 := by
  simp [massFunction, Measure.real, Measure.dirac_apply',
    measurableSet_le (by fun_prop : Measurable (fun p : ℝ≥0 ↦ (p : ℝ))) measurable_const,
    indicator, apply_ite ENNReal.toReal]

/-- Local finiteness makes the mass function nondecreasing. -/
theorem monotone_massFunction (μ : Measure ℝ≥0) [IsFiniteMeasureOnCompacts μ] :
    Monotone (massFunction μ) := by
  intro x y hxy
  have hfinite : μ {p : ℝ≥0 | (p : ℝ) ≤ y} ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := y.toNNReal)).measure_ne_top <|
      measure_mono (fun p (hp : (p : ℝ) ≤ y) ↦
        ⟨bot_le, by exact_mod_cast hp.trans (Real.le_coe_toNNReal y)⟩)
  exact measureReal_mono (fun p (hp : (p : ℝ) ≤ x) ↦ hp.trans hxy) hfinite

/-- Every cumulative mass function is measurable, even when infinite masses are replaced by
zero by the real-mass convention. -/
@[fun_prop]
theorem measurable_massFunction (μ : Measure ℝ≥0) : Measurable (massFunction μ) := by
  have hm : Monotone (fun x : ℝ ↦ μ {p : ℝ≥0 | (p : ℝ) ≤ x}) :=
    fun _ _ hxy ↦ measure_mono (fun _ hp ↦ hp.trans hxy)
  exact ENNReal.measurable_toReal.comp hm.measurable

/-- The mass function is continuous from the right, including at atoms. -/
theorem continuousWithinAt_massFunction (μ : Measure ℝ≥0) [IsFiniteMeasureOnCompacts μ]
    (x : ℝ) : ContinuousWithinAt (massFunction μ) (Ici x) x := by
  have hfin (r : ℝ) : μ {p : ℝ≥0 | (p : ℝ) ≤ r} ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := r.toNNReal)).measure_ne_top <|
      measure_mono (fun p hp ↦
        ⟨bot_le, by exact_mod_cast hp.trans (Real.le_coe_toNNReal r)⟩)
  have hinter : (⋂ r > x, {p : ℝ≥0 | (p : ℝ) ≤ r}) = {p : ℝ≥0 | (p : ℝ) ≤ x} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨le_of_forall_gt_imp_ge_of_dense, fun hp r hr ↦ hp.trans hr.le⟩
  have hlim := tendsto_measure_biInter_gt (μ := μ) (a := x)
    (s := fun r : ℝ ↦ {p : ℝ≥0 | (p : ℝ) ≤ r})
    (fun _ _ ↦ (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet)
    (fun _ _ _ hij _ hp ↦ hp.trans hij) ⟨x + 1, by linarith, hfin _⟩
  rw [hinter] at hlim
  rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton, tendsto_sup]
  exact ⟨(ENNReal.tendsto_toReal (hfin x)).comp hlim, continuousWithinAt_singleton⟩

end TauCeti

namespace MeasureTheory.Measure

/-- Integrability of an exponential kernel on `ℝ≥0` forces local finiteness. The parameter can
have either sign: continuity and strict positivity of the kernel suffice locally. -/
theorem isLocallyFiniteMeasure_of_integrable_exp_neg_mul {μ : Measure ℝ≥0} {t : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  refine ⟨{p | Real.exp (-(t * (x : ℝ))) / 2 < Real.exp (-(t * (p : ℝ)))}, ?_, ?_⟩
  · exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
      simp only [mem_ofPred_eq]
      linarith [Real.exp_pos (-(t * (x : ℝ)))])
  · exact hμ.measure_gt_lt_top (half_pos (Real.exp_pos _))

end MeasureTheory.Measure

namespace TauCeti

/-- An exponential upper bound for cumulative mass in terms of a Laplace transform. In
particular, at `t = 1 / x` with `x > 0` the factor is the constant `exp 1`. -/
theorem massFunction_le_exp_mul_laplaceTransform {μ : Measure ℝ≥0} {t : ℝ} (ht : 0 ≤ t)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) (x : ℝ) :
    massFunction μ x ≤ Real.exp (t * x) * laplaceTransform μ t := by
  have hsub : {p : ℝ≥0 | (p : ℝ) ≤ x} ⊆
      {p | Real.exp (-(t * x)) ≤ Real.exp (-(t * (p : ℝ)))} := by
    intro p hp
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp ht))
  have hb := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun p : ℝ≥0 ↦ (Real.exp_pos (-(t * (p : ℝ)))).le) hμ (Real.exp (-(t * x)))
  have hm := measureReal_mono hsub (hμ.measure_ge_lt_top (Real.exp_pos _)).ne
  have hbound := (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans hb
  have hscaled := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (t * x)).le
  simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    ← massFunction_def, ← laplaceTransform_apply] using hscaled

private theorem integral_massFunction_kernel {t : ℝ} (ht : 0 < t) (p : ℝ≥0) :
    ∫ v in Ioi (0 : ℝ), (Ici (p : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) v =
      Real.exp (-(t * (p : ℝ))) / t := by
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    ← Measure.restrict_congr_set
      ((Ioi_ae_eq_Ici (μ := volume) (a := (p : ℝ))).inter (.rfl (s := Ioi (0 : ℝ)))),
    Ioi_inter_Ioi, max_eq_left p.coe_nonneg]
  simpa only [neg_mul, neg_div_neg_eq] using integral_exp_mul_Ioi (neg_neg_of_pos ht) (p : ℝ)

private theorem integral_massFunction_kernel_left (μ : Measure ℝ≥0) (t v : ℝ) :
    (∫ p : ℝ≥0, (Ici (p : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) v ∂μ) =
      massFunction μ v * Real.exp (-(t * v)) := by
  have he : (fun p : ℝ≥0 ↦ (Ici (p : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) v) =
      {p : ℝ≥0 | (p : ℝ) ≤ v}.indicator (fun _ ↦ Real.exp (-(t * v))) := by
    ext p
    rfl
  rw [he, integral_indicator_const _ (measurableSet_le (by fun_prop) measurable_const),
    smul_eq_mul, massFunction]

private theorem integrable_massFunction_kernel {μ : Measure ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) :
    Integrable (fun z : ℝ≥0 × ℝ ↦
      (Ici (z.1 : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) z.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (fun z : ℝ≥0 × ℝ ↦
      (Ici (z.1 : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) z.2) := by
    exact (by fun_prop : Measurable (fun z : ℝ≥0 × ℝ ↦ Real.exp (-(t * z.2)))).indicator
      (measurableSet_le (by fun_prop) measurable_snd)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun p ↦ ?_, ?_⟩
  · dsimp only
    exact ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0).congr_fun
      (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi).indicator measurableSet_Ici
  · refine (hμ.div_const t).congr (.of_forall fun p ↦ ?_)
    dsimp only
    rw [← integral_massFunction_kernel ht p]
    apply integral_congr_ae
    exact .of_forall fun v ↦ by
      dsimp only
      rw [Real.norm_of_nonneg]
      exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _

/-- Integrability of the exponential kernel against a measure implies integrability of its
exponentially weighted mass function on the positive half-line. -/
theorem integrableOn_massFunction_mul_exp_neg_mul {μ : Measure ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) :
    IntegrableOn (fun v ↦ massFunction μ v * Real.exp (-(t * v))) (Ioi 0) := by
  have := μ.isLocallyFiniteMeasure_of_integrable_exp_neg_mul hμ
  have hi := (integrable_massFunction_kernel ht hμ).integral_prod_right
  exact hi.congr (.of_forall fun v ↦ integral_massFunction_kernel_left μ t v)

/-- **Laplace integration by parts.** At a positive parameter with integrable exponential
kernel, the Laplace–Stieltjes transform is the parameter times the ordinary Laplace integral
of the mass function. No assumption of finite total mass is required. -/
theorem laplaceTransform_eq_mul_integral_massFunction {μ : Measure ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) :
    laplaceTransform μ t =
      t * ∫ v in Ioi (0 : ℝ), massFunction μ v * Real.exp (-(t * v)) := by
  have := μ.isLocallyFiniteMeasure_of_integrable_exp_neg_mul hμ
  have hswap := integral_integral_swap
    (f := fun (p : ℝ≥0) v ↦ (Ici (p : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) v)
    (integrable_massFunction_kernel ht hμ)
  simp_rw [integral_massFunction_kernel ht] at hswap
  rw [integral_div] at hswap
  simp_rw [integral_massFunction_kernel_left] at hswap
  rw [laplaceTransform_apply]
  exact (div_eq_iff ht.ne').mp hswap |>.trans (mul_comm _ _)

end TauCeti
