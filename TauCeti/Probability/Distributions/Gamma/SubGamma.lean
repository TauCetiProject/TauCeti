/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Moments.Basic

/-!
# Gamma variables are sub-gamma

A centred gamma variable with positive shape `a` and positive rate `r` is sub-gamma on the right
with variance factor `a / r ^ 2` and scale parameter `1 / r`
(`TauCeti.Probability.hasSubgammaMGF_gammaMeasure`), and for any constant shift `m`, its scale
parameter cannot be reduced below `1 / r`
(`TauCeti.Probability.not_hasSubgammaMGF_gammaMeasure_of_lt`).

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.4.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- A centred gamma variable with shape `a > 0` and rate `r > 0` is sub-gamma on the right with
variance factor `a / r ^ 2` and scale parameter `1 / r`. -/
theorem hasSubgammaMGF_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    TauCeti.HasSubgammaMGF (fun x ↦ x - a / r) (a / r ^ 2).toNNReal r⁻¹.toNNReal
      (gammaMeasure a r) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [TauCeti.hasSubgammaMGF_iff]
  intro t ht hct
  have htr : t < r := by
    rwa [Real.coe_toNNReal _ (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr, mul_one] at hct
  have hint_id : Integrable (fun x ↦ Real.exp (t * x)) (gammaMeasure a r) :=
    integrable_exp_mul_id_gammaMeasure ha hr htr
  have hint : Integrable (fun x ↦ Real.exp (t * (x - a / r))) (gammaMeasure a r) :=
    integrable_exp_mul_sub_const_iff.2 hint_id
  refine ⟨hint, ?_⟩
  have h1tr : 0 < 1 - t / r := sub_pos.2 ((div_lt_one hr).2 htr)
  have hmgf : mgf (fun x ↦ x - a / r) (gammaMeasure a r) t =
      Real.exp (-a * Real.log (1 - t / r) - t * (a / r)) := by
    have hsub : mgf (fun x ↦ x - a / r) (gammaMeasure a r) t =
        Real.exp (-(t * (a / r))) * mgf id (gammaMeasure a r) t := mgf_sub_const (a / r)
    rw [hsub, mgf_id_gammaMeasure ha hr htr, Real.rpow_def_of_pos h1tr, ← Real.exp_add]
    congr 1
    ring
  rw [hmgf, Real.exp_le_exp, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (inv_nonneg.2 hr.le)]
  have hlog := Real.neg_log_one_sub_sub_le (div_nonneg ht hr.le) ((div_lt_one hr).2 htr)
  calc -a * Real.log (1 - t / r) - t * (a / r)
      = a * (-Real.log (1 - t / r) - t / r) := by ring
    _ ≤ a * ((t / r) ^ 2 / (2 * (1 - t / r))) := by gcongr
    _ = a / r ^ 2 * t ^ 2 / (2 * (1 - r⁻¹ * t)) := by field_simp

/-- Sanity check of `TauCeti.HasSubgammaMGF`: for any constant shift `m`, the scale parameter of
a gamma law cannot be lowered below `1 / r`, whatever the variance factor, because `exp (r * X)`
is not integrable. -/
theorem not_hasSubgammaMGF_gammaMeasure_of_lt {a r : ℝ} (ha : 0 < a) (m : ℝ) (v : ℝ≥0)
    {c : ℝ≥0} (hc : (c : ℝ) < r⁻¹) :
    ¬ TauCeti.HasSubgammaMGF (fun x ↦ x - m) v c (gammaMeasure a r) := by
  have hr_inv : 0 < r⁻¹ := lt_of_le_of_lt c.coe_nonneg hc
  have hr : 0 < r := inv_pos.1 hr_inv
  intro h
  have hcr : (c : ℝ) * r < 1 := by
    simpa [inv_mul_cancel₀ hr.ne'] using mul_lt_mul_of_pos_right hc hr
  have hint := h.integrable_exp_mul hr.le hcr
  have hint_id : Integrable (fun x ↦ Real.exp (r * x)) (gammaMeasure a r) :=
    integrable_exp_mul_sub_const_iff.1 hint
  exact not_integrable_exp_mul_id_gammaMeasure ha hr le_rfl hint_id

end TauCeti.Probability
