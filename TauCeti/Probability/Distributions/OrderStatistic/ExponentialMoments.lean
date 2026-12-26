/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile

/-!
# Exponential moments of iid order statistics

The rank controls how much each tail of the parent law contributes to exponential
integrability. For the zero-based rank `k` in a sample of size `n`, the quantile of the
parent law is weighted by a beta density with shapes `k + 1` and `n - k`. This criterion
allows atoms. For quantiles built from logarithms of `u` and `1 - u`, the two shapes give
sharp inequalities, including divergence at the finite endpoints. We compute the domains
for exponential and logistic samples.
-/

open MeasureTheory ProbabilityTheory Set Real

public section

namespace TauCeti.Probability

variable {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Test the exponential moment at `t` using the parent quantile and the rank density. -/
theorem mem_integrableExpSet_id_map_orderStatistic_pi_iff (k : Fin n) (t : ℝ) :
    t ∈ integrableExpSet id ((Measure.pi fun _ : Fin n => μ).map (orderStatistic k)) ↔
      Integrable (fun u => exp (t * μ.quantile u))
        (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)) := by
  rw [map_orderStatistic_pi_eq_map_betaMeasure_quantile, integrableExpSet, mem_ofPred_eq,
    integrable_map_measure (by fun_prop) μ.measurable_quantile.aemeasurable]
  simp only [Function.comp_def, id_eq]

/-- For a quantile `m + a log u - b log (1 - u)`, the two endpoint exponents determine
the entire domain. A zero coefficient imposes no restriction from that endpoint. -/
theorem integrableExpSet_id_map_orderStatistic_pi_of_quantile_eq_log (k : Fin n)
    {m a b : ℝ} (h : ∀ u ∈ Ioo (0 : ℝ) 1,
      μ.quantile u = m + a * log u - b * log (1 - u)) :
    integrableExpSet id ((Measure.pi fun _ : Fin n => μ).map (orderStatistic k)) =
      {t | -((k : ℝ) + 1) < a * t ∧ b * t < (n : ℝ) - k} := by
  have ha : 0 < (k : ℝ) + 1 := by positivity
  have hb : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast k.isLt)
  ext t
  have he : (fun u => exp (t * μ.quantile u)) =ᵐ[betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)]
      fun u => exp (t * m) * (u ^ (a * t) * (1 - u) ^ (-(b * t))) := by
    filter_upwards [ae_mem_Ioo_betaMeasure _ _] with u hu
    rw [h u hu, Real.rpow_def_of_pos hu.1, Real.rpow_def_of_pos (sub_pos.mpr hu.2),
      ← exp_add, ← exp_add]
    congr 1
    ring
  rw [mem_integrableExpSet_id_map_orderStatistic_pi_iff, mem_ofPred_eq,
    integrable_congr he,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (exp_ne_zero _)),
    integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha hb]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

/-- Each rank below the maximum adds one rate to the upper endpoint of the
exponential-integrability domain of an exponential sample. -/
@[simp]
theorem integrableExpSet_id_map_orderStatistic_pi_expMeasure (k : Fin n) {r : ℝ} (hr : 0 < r) :
    integrableExpSet id ((Measure.pi fun _ : Fin n => expMeasure r).map (orderStatistic k)) =
      Iio (((n : ℝ) - k) * r) := by
  have := isProbabilityMeasure_expMeasure hr
  have h (u : ℝ) (hu : u ∈ Ioo 0 1) :
      (expMeasure r).quantile u = 0 + 0 * log u - r⁻¹ * log (1 - u) := by
    rw [quantile_expMeasure hr hu, div_eq_mul_inv]
    ring
  rw [integrableExpSet_id_map_orderStatistic_pi_of_quantile_eq_log k h]
  ext t
  simp only [mem_ofPred_eq, zero_mul, neg_lt_zero, show 0 < (k : ℝ) + 1 by positivity,
    true_and, mem_Iio, inv_mul_lt_iff₀ hr, mul_comm r]

/-- The two endpoints for a logistic sample have distances from zero proportional
to the rank counted from the left and from the right, respectively. -/
@[simp]
theorem integrableExpSet_id_map_orderStatistic_pi_logisticMeasure (k : Fin n) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    integrableExpSet id ((Measure.pi fun _ : Fin n => logisticMeasure m s).map
      (orderStatistic k)) = Ioo (-((k : ℝ) + 1) / s) (((n : ℝ) - k) / s) := by
  have := isProbabilityMeasure_logisticMeasure hs m
  have h (u : ℝ) (hu : u ∈ Ioo 0 1) :
      (logisticMeasure m s).quantile u = m + s * log u - s * log (1 - u) := by
    rw [quantile_logisticMeasure hs m hu, Real.log_div hu.1.ne' (sub_pos.mpr hu.2).ne']
    ring
  rw [integrableExpSet_id_map_orderStatistic_pi_of_quantile_eq_log k h]
  ext t
  rw [mem_ofPred_eq, mem_Ioo, div_lt_iff₀ hs, lt_div_iff₀ hs, mul_comm t]

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti

/-- Transfer the domain of the order statistic under the product law to independent
observations, which may have different laws. -/
theorem integrableExpSet_orderStatistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Fin n → Measure ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) (k : Fin n) :
    integrableExpSet (fun ω => orderStatistic k fun i => X i ω) P =
      integrableExpSet id ((Measure.pi μ).map (orderStatistic k)) :=
  ((hasLaw_map (measurable_orderStatistic k).aemeasurable).comp
    (hindep.hasLaw_pi hlaw)).integrableExpSet_eq

end ProbabilityTheory.iIndepFun
