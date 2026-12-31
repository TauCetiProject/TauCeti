/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.MeasureTheory.Measure.Stieltjes.Basic

/-!
# Mass functions and Laplace integration by parts

The mass function of a measure on `ℝ≥0` is its mass below a real threshold, extended by zero
to negative thresholds. For locally finite measures it is nonnegative, nondecreasing and
measurable, and it is continuous exactly at the points the measure does not charge. Scaling and
dilating the measure rescale the values and the argument of its mass function, and the half-line
masses of a restricted and rescaled measure are differences of its values. Integrability of
a single exponential kernel implies local finiteness; the measure need not have finite total mass.

The main result transfers the Laplace transform from the measure to its mass function:
`laplaceTransform μ t = t * ∫ v in Ioi 0, massFunction μ v * exp (-(t * v))`.
The weighted mass function is integrable whenever the original kernel is integrable and `t > 0`.
For a locally finite measure the two integrability statements are equivalent.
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

/-- The mass function is the cumulative real mass of the pushforward to the real line. -/
theorem massFunction_eq_map_real_Iic (μ : Measure ℝ≥0) (x : ℝ) :
    massFunction μ x = (μ.map ((↑) : ℝ≥0 → ℝ)).real (Iic x) := by
  rw [map_measureReal_apply measurable_coe_nnreal_real measurableSet_Iic]
  rfl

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
  rw [massFunction_eq_map_real_Iic, Measure.map_dirac, Measure.dirac_real_Iic]

/-- Scaling a measure scales its mass function. At `c = ∞` both sides are zero. -/
@[simp]
theorem massFunction_smul_measure (c : ℝ≥0∞) (μ : Measure ℝ≥0) (x : ℝ) :
    massFunction (c • μ) x = c.toReal * massFunction μ x := by
  simp only [massFunction, measureReal_ennreal_smul_apply]

/-- Dilating a measure by `c ≠ 0` rescales the argument of its mass function. -/
@[simp]
theorem massFunction_map_const_mul (μ : Measure ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) (x : ℝ) :
    massFunction (μ.map (c * ·)) x = massFunction μ (x / c) := by
  rw [massFunction, map_measureReal_apply (by fun_prop)
    (measurableSet_le (by fun_prop) measurable_const), massFunction]
  congr 1
  ext p
  simp only [mem_preimage, mem_ofPred_eq, NNReal.coe_mul]
  rw [le_div_iff₀' (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc))]

/-- The mass which a measure `μ` on `ℝ≥0`, restricted to `[0, t s]` and rescaled by `p ↦ p / t`,
gives to `(x, ∞)`, in terms of the mass function of `μ`. -/
theorem measureReal_map_div_restrict_Ioi {μ : Measure ℝ≥0} {t s : ℝ} (ht : 0 < t)
    (hfin : μ {p : ℝ≥0 | (p : ℝ) ≤ t * s} ≠ ∞) (x : ℝ) :
    ((μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}).map fun p : ℝ≥0 ↦ (p : ℝ) / t).real (Ioi x) =
      massFunction μ (t * s) - massFunction μ (t * min x s) := by
  have hmeas (y : ℝ) : MeasurableSet {p : ℝ≥0 | (p : ℝ) ≤ y} :=
    measurableSet_le measurable_coe_nnreal_real measurable_const
  have hsub : {p : ℝ≥0 | (p : ℝ) ≤ t * min x s} ⊆ {p : ℝ≥0 | (p : ℝ) ≤ t * s} := fun p hp ↦
    le_trans hp (mul_le_mul_of_nonneg_left (min_le_right x s) ht.le)
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    measureReal_restrict_apply ((by fun_prop : Measurable fun p : ℝ≥0 ↦ (p : ℝ) / t)
      measurableSet_Ioi), massFunction_def, massFunction_def,
    ← measureReal_sdiff hsub (hmeas _) hfin]
  congr 1
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, Set.mem_sdiff, lt_div_iff₀' ht,
    mul_min_of_nonneg _ _ ht.le, le_min_iff, not_and, not_le]
  grind

/-- If the mass function takes nonzero values at arbitrarily large thresholds, the measure is
locally finite: the mass function vanishes above any threshold of infinite mass. -/
theorem isLocallyFiniteMeasure_of_frequently_massFunction_ne_zero {μ : Measure ℝ≥0}
    (h : ∃ᶠ x in atTop, massFunction μ x ≠ 0) : IsLocallyFiniteMeasure μ := by
  refine μ.isLocallyFiniteMeasure_of_measure_Iic_lt_top fun t ↦ ?_
  obtain ⟨x, hx, htx⟩ := (h.and_eventually (eventually_ge_atTop (t : ℝ))).exists
  have hfin : μ {p : ℝ≥0 | (p : ℝ) ≤ x} < ∞ := by
    rw [lt_top_iff_ne_top]
    exact fun htop ↦ hx (by rw [massFunction_def, measureReal_def, htop, ENNReal.toReal_top])
  exact (measure_mono fun p hp ↦ (NNReal.coe_le_coe.mpr hp).trans htx).trans_lt hfin

/-- Local finiteness makes the mass function nondecreasing. -/
theorem monotone_massFunction (μ : Measure ℝ≥0) [IsFiniteMeasureOnCompacts μ] :
    Monotone (massFunction μ) := by
  intro x y hxy
  simpa only [Measure.cumulativeStieltjes_apply, ← massFunction_eq_map_real_Iic] using
    ((μ.map ((↑) : ℝ≥0 → ℝ)).cumulativeStieltjes (μ.map_coe_nnreal_Iic_ne_top)).mono hxy

/-- Every cumulative mass function is measurable, even when infinite masses are replaced by
zero by the real-mass convention. -/
@[fun_prop]
theorem measurable_massFunction (μ : Measure ℝ≥0) : Measurable (massFunction μ) := by
  have hm : Monotone (fun x : ℝ ↦ μ {p : ℝ≥0 | (p : ℝ) ≤ x}) :=
    fun _ _ hxy ↦ measure_mono (fun _ hp ↦ hp.trans hxy)
  have he : massFunction μ = fun x : ℝ ↦ (μ {p : ℝ≥0 | (p : ℝ) ≤ x}).toReal :=
    funext fun x ↦ by rw [massFunction_def, measureReal_def]
  rw [he]
  exact hm.measurable.ennreal_toReal

/-- The mass function is continuous from the right, including at atoms. -/
theorem continuousWithinAt_massFunction (μ : Measure ℝ≥0) [IsFiniteMeasureOnCompacts μ]
    (x : ℝ) : ContinuousWithinAt (massFunction μ) (Ici x) x := by
  refine (((μ.map ((↑) : ℝ≥0 → ℝ)).cumulativeStieltjes
    (μ.map_coe_nnreal_Iic_ne_top)).right_continuous x).congr (fun y _ ↦ ?_) ?_ <;>
    rw [Measure.cumulativeStieltjes_apply, massFunction_eq_map_real_Iic]

/-- The mass function of a locally finite measure is continuous at `x` if and only if the measure
does not charge `x`. -/
theorem continuousAt_massFunction_iff (μ : Measure ℝ≥0) [IsFiniteMeasureOnCompacts μ] (x : ℝ) :
    ContinuousAt (massFunction μ) x ↔ μ {p : ℝ≥0 | (p : ℝ) = x} = 0 := by
  set F := (μ.map ((↑) : ℝ≥0 → ℝ)).cumulativeStieltjes μ.map_coe_nnreal_Iic_ne_top
  have hF : ⇑F = massFunction μ := by
    ext y
    rw [Measure.cumulativeStieltjes_apply, massFunction_eq_map_real_Iic]
  have hx : μ {p : ℝ≥0 | (p : ℝ) = x} = F.measure {x} := by
    simp only [F, Measure.measure_cumulativeStieltjes, preimage, mem_singleton_iff,
      Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton x)]
  rw [← hF, hx, F.continuousAt_iff_measure_singleton_eq_zero]

/-- An exponential upper bound for cumulative mass in terms of a Laplace transform. At
`t = x⁻¹` the factor is the constant `exp 1`; see
`massFunction_le_exp_one_mul_laplaceTransform_inv`. -/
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

/-- At parameter `x⁻¹`, cumulative mass up to `x` is at most `exp 1` times the Laplace
transform. The bound is the case `t = x⁻¹` of `massFunction_le_exp_mul_laplaceTransform` for
`x > 0`. No sign condition is needed: for `x < 0` the mass vanishes, and at `x = 0` the
parameter is `0`, where the factor `exp 0 = 1` is below `exp 1`. -/
theorem massFunction_le_exp_one_mul_laplaceTransform_inv {μ : Measure ℝ≥0} {x : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(x⁻¹ * (p : ℝ)))) μ) :
    massFunction μ x ≤ Real.exp 1 * laplaceTransform μ x⁻¹ := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [massFunction_of_neg μ hx]
    exact mul_nonneg (Real.exp_pos 1).le (laplaceTransform_nonneg μ _)
  · refine (massFunction_le_exp_mul_laplaceTransform le_rfl (by simpa using hμ) 0).trans ?_
    rw [mul_zero, Real.exp_zero, inv_zero]
    exact mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one)
      (laplaceTransform_nonneg μ 0)
  · simpa only [inv_mul_cancel₀ hx.ne'] using
      massFunction_le_exp_mul_laplaceTransform (inv_nonneg.mpr hx.le) hμ x

private theorem integral_massFunction_kernel {t : ℝ} (ht : 0 < t) (p : ℝ≥0) :
    ∫ v in Ioi (0 : ℝ), (Ici (p : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) v =
      Real.exp (-(t * (p : ℝ))) / t := by
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    ← Measure.restrict_congr_set
      ((Ioi_ae_eq_Ici (μ := volume) (a := (p : ℝ))).inter (.rfl (s := Ioi (0 : ℝ)))),
    Ioi_inter_Ioi, max_eq_left p.coe_nonneg]
  simpa only [neg_mul, neg_div_neg_eq] using integral_exp_mul_Ioi (neg_neg_of_pos ht) (p : ℝ)

private theorem massFunction_kernel_eq_indicator (t v : ℝ) :
    (fun p : ℝ≥0 ↦ (Ici (p : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) v) =
      {p : ℝ≥0 | (p : ℝ) ≤ v}.indicator (fun _ ↦ Real.exp (-(t * v))) := by
  ext p
  simp only [indicator_apply, mem_Ici, mem_ofPred_eq]

private theorem norm_massFunction_kernel (t : ℝ) (z : ℝ≥0 × ℝ) :
    ‖(Ici (z.1 : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) z.2‖ =
      (Ici (z.1 : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) z.2 :=
  Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)

private theorem measurable_massFunction_kernel (t : ℝ) :
    Measurable (fun z : ℝ≥0 × ℝ ↦
      (Ici (z.1 : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) z.2) :=
  (by fun_prop : Measurable (fun z : ℝ≥0 × ℝ ↦ Real.exp (-(t * z.2)))).indicator
    (measurableSet_le (by fun_prop) measurable_snd)

private theorem integral_massFunction_kernel_left (μ : Measure ℝ≥0) (t v : ℝ) :
    (∫ p : ℝ≥0, (Ici (p : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) v ∂μ) =
      massFunction μ v * Real.exp (-(t * v)) := by
  rw [massFunction_kernel_eq_indicator, integral_indicator_const _
    (measurableSet_le (by fun_prop) measurable_const), smul_eq_mul, massFunction]

private theorem integrable_massFunction_kernel {μ : Measure ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) :
    Integrable (fun z : ℝ≥0 × ℝ ↦
      (Ici (z.1 : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) z.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff
    (measurable_massFunction_kernel t).aestronglyMeasurable).mpr ⟨.of_forall fun p ↦ ?_, ?_⟩
  · dsimp only
    exact ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0).congr_fun
      (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi).indicator measurableSet_Ici
  · refine (hμ.div_const t).congr (.of_forall fun p ↦ ?_)
    dsimp only
    simp only [norm_massFunction_kernel t (p, _), integral_massFunction_kernel ht p]

/-- Integrability of the exponential kernel against a measure implies integrability of its
exponentially weighted mass function on the positive half-line. -/
theorem integrableOn_massFunction_mul_exp_neg_mul {μ : Measure ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) :
    IntegrableOn (fun v ↦ massFunction μ v * Real.exp (-(t * v))) (Ioi 0) := by
  have := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ Real.exp_pos (-(t * (p : ℝ)))) hμ
  have hi := (integrable_massFunction_kernel ht hμ).integral_prod_right
  exact hi.congr (.of_forall fun v ↦ integral_massFunction_kernel_left μ t v)

/-- For a locally finite measure and `t > 0`, integrability of the exponential kernel is equivalent
to integrability of the exponentially weighted mass function on the positive half-line. -/
theorem integrableOn_massFunction_mul_exp_neg_mul_iff {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v ↦ massFunction μ v * Real.exp (-(t * v))) (Ioi 0) ↔
      Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ := by
  refine ⟨fun h ↦ ?_, integrableOn_massFunction_mul_exp_neg_mul ht⟩
  have hK : Integrable (fun z : ℝ≥0 × ℝ ↦
      (Ici (z.1 : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) z.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff'
      (measurable_massFunction_kernel t).aestronglyMeasurable).mpr ⟨.of_forall fun v ↦ ?_, ?_⟩
    · dsimp only
      rw [massFunction_kernel_eq_indicator]
      have hfin := μ.map_coe_nnreal_Iic_ne_top v
      rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iic] at hfin
      exact (integrable_indicator_iff (measurableSet_le (by fun_prop) measurable_const)).mpr
        (integrableOn_const hfin)
    · refine h.congr (.of_forall fun v ↦ ?_)
      simp only [norm_massFunction_kernel t (_, v), integral_massFunction_kernel_left]
  refine (hK.integral_prod_left.mul_const t).congr (.of_forall fun p ↦ ?_)
  dsimp only
  rw [integral_massFunction_kernel ht, div_mul_cancel₀ _ ht.ne']

/-- **Laplace integration by parts.** At a positive parameter with integrable exponential
kernel, the Laplace–Stieltjes transform is the parameter times the ordinary Laplace integral
of the mass function. No assumption of finite total mass is required. -/
theorem laplaceTransform_eq_mul_integral_massFunction {μ : Measure ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) :
    laplaceTransform μ t =
      t * ∫ v in Ioi (0 : ℝ), massFunction μ v * Real.exp (-(t * v)) := by
  have := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ Real.exp_pos (-(t * (p : ℝ)))) hμ
  have hswap := integral_integral_swap
    (f := fun (p : ℝ≥0) v ↦ (Ici (p : ℝ)).indicator (fun v ↦ Real.exp (-(t * v))) v)
    (integrable_massFunction_kernel ht hμ)
  simp_rw [integral_massFunction_kernel ht] at hswap
  rw [integral_div] at hswap
  simp_rw [integral_massFunction_kernel_left] at hswap
  rw [laplaceTransform_apply]
  exact (div_eq_iff ht.ne').mp hswap |>.trans (mul_comm _ _)

/-- **Laplace integration by parts, rescaled.** At the parameter `x⁻¹` the Laplace transform is
the average of the mass function at the thresholds `x v` against `e^{-v} dv`. If the exponential
kernel is not integrable at `x⁻¹`, both sides are zero. -/
theorem laplaceTransform_inv_eq_integral_massFunction_mul (μ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure μ] {x : ℝ} (hx : 0 < x) :
    laplaceTransform μ x⁻¹ = ∫ v in Ioi (0 : ℝ), massFunction μ (x * v) * Real.exp (-v) := by
  have h := integral_comp_mul_left_Ioi
    (fun v ↦ massFunction μ v * Real.exp (-(x⁻¹ * v))) 0 hx
  simp only [mul_zero, inv_mul_cancel_left₀ hx.ne', smul_eq_mul] at h
  rw [h]
  by_cases hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(x⁻¹ * (p : ℝ)))) μ
  · exact laplaceTransform_eq_mul_integral_massFunction (inv_pos.mpr hx) hμ
  · rw [laplaceTransform_apply, integral_undef hμ, integral_undef
      (mt (integrableOn_massFunction_mul_exp_neg_mul_iff (inv_pos.mpr hx)).mp hμ), mul_zero]

end TauCeti
