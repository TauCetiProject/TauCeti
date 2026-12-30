/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.PDF

/-!
# The essential supremum of the exponential density

The exponential density of rate `r > 0` has essential supremum `r`, its value at `0`. Together
with the variance `r⁻²`, this gives `(ess sup g)² Var (g(x) dx) = 1`, the equality case of the
upper bound `(ess sup g)² Var ≤ 1` for log-concave densities on `ℝ`
(`TauCeti.LogConcave.essSup_sq_mul_variance_le_one`). Translated to its barycenter, the exponential
density takes at `0` the value `e⁻¹ ess sup g`, the equality case of the barycenter bound
`TauCeti.LogConcave.exp_neg_finrank_mul_essSup_le`, whose constant on `ℝ` is `e⁻¹`.

## Main results

* `TauCeti.essSup_exponentialPDF`: `ess sup (exponentialPDF r) = r`.
* `TauCeti.essSup_exponentialPDF_sq_mul_variance`: `(ess sup g)² Var (g(x) dx) = 1`.
* `TauCeti.integral_id_withDensity_exponentialPDF_add_inv`,
  `TauCeti.exponentialPDF_inv_eq_exp_neg_one_mul_essSup`: the exponential density translated to its
  barycenter has barycenter `0` and value `e⁻¹ ess sup` there.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-- The essential supremum of the exponential density of rate `r > 0` is its value `r` at `0`. For
`r ≤ 0` both sides are `0`. -/
@[simp]
theorem essSup_exponentialPDF (r : ℝ) :
    essSup (exponentialPDF r) volume = ENNReal.ofReal r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Probability.exponentialPDF_eq_zero_of_nonpos hr, ENNReal.ofReal_of_nonpos hr]
    exact ENNReal.essSup_eq_zero_iff.2 .rfl
  refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)) ?_
  · rw [exponentialPDF_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with hx
    · exact mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.2 (by nlinarith))
    · exact hr.le
  -- At `x > 0` the density is continuous, so it is at most its essential supremum; let `x → 0⁺`.
  have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (r * Real.exp (-(r * x))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ ENNReal.ofReal (r * Real.exp (-(r * x))))
      (nhdsWithin 0 (Ioi 0)) (nhds (ENNReal.ofReal r)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  have hx' : exponentialPDF r =ᶠ[nhds x] fun y ↦ ENNReal.ofReal (r * Real.exp (-(r * y))) :=
    (eventually_gt_nhds hx).mono fun y hy ↦ exponentialPDF_of_nonneg hy.le
  rw [← exponentialPDF_of_nonneg hx.le]
  refine le_essSup_of_lowerSemicontinuousAt
    ((hcont.continuousAt.congr hx'.symm).lowerSemicontinuousAt) ?_
  simp [Measure.support_eq_univ]

/-- **The exponential density attains the upper bound:** for the exponential density of rate
`r > 0`, `(ess sup g)² Var (g(x) dx) = r² · r⁻² = 1`. -/
theorem essSup_exponentialPDF_sq_mul_variance {r : ℝ} (hr : 0 < r) :
    (essSup (exponentialPDF r) volume).toReal ^ 2 *
      variance id (volume.withDensity (exponentialPDF r)) = 1 := by
  rw [← TauCeti.Probability.expMeasure_eq_withDensity,
    TauCeti.Probability.variance_id_expMeasure hr,
    essSup_exponentialPDF, ENNReal.toReal_ofReal hr.le]
  field_simp

/-- The exponential density of rate `r > 0` translated to its barycenter,
`x ↦ r e^{-(r x + 1)}` on `[-r⁻¹, ∞)`, has barycenter `0`. For `r ≤ 0` the density is `0`. -/
theorem integral_id_withDensity_exponentialPDF_add_inv (r : ℝ) :
    ∫ x, x ∂volume.withDensity (fun x ↦ exponentialPDF r (x + r⁻¹)) = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Probability.exponentialPDF_eq_zero_of_nonpos hr]
  have hmap : volume.withDensity (fun x ↦ exponentialPDF r (x + r⁻¹)) =
      (expMeasure r).map (· + -r⁻¹) := by
    simp [TauCeti.Probability.expMeasure_eq_withDensity]
  have := isProbabilityMeasure_expMeasure hr
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure r) :=
    (TauCeti.Probability.memLp_id_expMeasure hr).integrable one_le_two
  rw [hmap, integral_map (by fun_prop) (by fun_prop),
    integral_add hint (integrable_const _), TauCeti.Probability.integral_id_expMeasure hr]
  simp

/-- **The centred exponential density attains the barycenter bound:** the exponential density of
rate `r > 0` translated to its barycenter takes at `0` the value `r e^{-1}`, which is `e^{-1}`
times its essential supremum `r`; so the barycenter bound
`TauCeti.LogConcave.exp_neg_finrank_mul_essSup_le` is sharp on `ℝ`. For `r ≤ 0` both sides are
`0`. -/
theorem exponentialPDF_inv_eq_exp_neg_one_mul_essSup (r : ℝ) :
    exponentialPDF r r⁻¹ =
      ENNReal.ofReal (Real.exp (-1)) * essSup (fun x ↦ exponentialPDF r (x + r⁻¹)) volume := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Probability.exponentialPDF_eq_zero_of_nonpos hr]
  have hess : essSup (fun x ↦ exponentialPDF r (x + r⁻¹)) volume = ENNReal.ofReal r := by
    have h := essSup_map_measure (g := exponentialPDF r) (f := (· + r⁻¹)) (μ := volume)
      (measurable_exponentialPDFReal r).ennreal_ofReal.aemeasurable (by fun_prop)
    rw [map_add_right_eq_self, essSup_exponentialPDF] at h
    exact h.symm
  rw [hess, exponentialPDF_of_nonneg (inv_pos.2 hr).le, ← ENNReal.ofReal_mul
    (Real.exp_pos _).le, mul_inv_cancel₀ hr.ne', mul_comm]

end TauCeti
