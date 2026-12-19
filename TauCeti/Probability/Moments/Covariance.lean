/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib

/-!
# Covariance from two independent draws and paired averages

The expected product of two oppositely oriented increments on the same pair of draws is
minus twice the covariance. Averaging an observable with a measure-preserving transform
gives half the sum of its variance and the covariance of the pair.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- The expected product of oppositely oriented increments on the same two independent
draws is minus twice the covariance. -/
theorem integrable_two_copy_sub_mul_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    let D := fun z : α × α ↦ (f z.1 - f z.2) * (g z.2 - g z.1)
    Integrable D (μ.prod μ) ∧ (∫ z, D z ∂μ.prod μ) = -2 * covariance f g μ := by
  intro D
  have hf' := hf.integrable (by norm_num)
  have hg' := hg.integrable (by norm_num)
  have hfg := hf.integrable_mul hg
  have he : D = fun z ↦ (f z.1 * g z.2 + g z.1 * f z.2) -
      ((f * g) z.1 + (f * g) z.2) := by
    funext z
    simp only [D, Pi.mul_apply]
    ring
  rw [he]
  have ha := (hf'.mul_prod hg').add (hg'.mul_prod hf')
  have hb := (hfg.comp_fst μ).add (hfg.comp_snd μ)
  refine ⟨ha.sub hb, ?_⟩
  change Integrable (fun z : α × α ↦ f z.1 * g z.2 + g z.1 * f z.2) (μ.prod μ) at ha
  change Integrable (fun z : α × α ↦ (f * g) z.1 + (f * g) z.2) (μ.prod μ) at hb
  rw [integral_sub ha hb, integral_add (hf'.mul_prod hg') (hg'.mul_prod hf'),
    integral_add (hfg.comp_fst μ) (hfg.comp_snd μ), integral_prod_mul, integral_prod_mul,
    integral_fun_fst, integral_fun_snd, covariance_eq_sub hf hg]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Variance of the average of an observable and a measure-preserving transform of it. -/
theorem variance_add_comp_div_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    variance (fun x ↦ (f x + f (T x)) / 2) μ = (variance f μ + covariance f (f ∘ T) μ) / 2 := by
  have hv : variance (f ∘ T) μ = variance f μ := hT.variance_fun_comp hf.aemeasurable
  have he (x) : (f x + f (T x)) / 2 = (1 / 2 : ℝ) * (f + f ∘ T) x := by
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  simp_rw [he]
  rw [variance_const_mul, variance_add hf (hf.comp_measurePreserving hT), hv]
  ring

end ProbabilityTheory
