/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws
public import TauCeti.Statistics.ExponentialFamily.LogPartition

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The visible log-likelihood of a restricted Boltzmann machine

The logarithm of the visible mass is the difference of two log partition functions, one
with the visible configuration fixed and one over all pairs. Their derivatives are means
of the sufficient statistic under the hidden conditional law and the joint law, respectively.
The conditional mean `condStat` has logistic coordinates at the hidden biases, the observed
bits at the visible biases, and products of the two at the weights.

The derivative for an arbitrary data law is obtained by averaging the pointwise derivatives.
Its representing vector is the data mean minus the model mean of `condStat`; in particular it
vanishes when the data law is the visible law itself, so every machine is a critical point of its
own average log-likelihood.

## References

* A. Fischer and C. Igel, *Training restricted Boltzmann machines: an introduction*,
  Pattern Recognition **47** (2014), 25–39, eqs. (26)–(31) of the preprint.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mean of the sufficient statistic under the conditional law of the hidden layer
given the visible configuration `v`. -/
def condStat (θ : Params ι κ) (v : ι → Bool) : Params ι κ :=
  ∫ h, suffStat v h ∂hiddenKernel θ v

theorem condStat_def (θ : Params ι κ) (v : ι → Bool) :
    condStat θ v = ∫ h, suffStat v h ∂hiddenKernel θ v := (rfl)

private theorem condStat_apply (θ : Params ι κ) (v : ι → Bool) (a : (κ × ι) ⊕ ι ⊕ κ) :
    condStat θ v a = ∫ h, suffStat v h a ∂hiddenKernel θ v := by
  rw [condStat_def]
  simpa only [PiLp.proj_apply] using
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : (κ × ι) ⊕ ι ⊕ κ ↦ ℝ) a).integral_comp_comm
      (Integrable.of_finite (f := suffStat v) (μ := hiddenKernel θ v))).symm

private theorem integral_bit_hiddenKernel (θ : Params ι κ) (v : ι → Bool) (i : κ) :
    (∫ h, bit h i ∂hiddenKernel θ v) = sigmoid (hiddenField θ v i) := by
  have hbit : (fun h : κ → Bool ↦ bit h i) =
      {h | h i = true}.indicator (1 : (κ → Bool) → ℝ) := by
    funext h
    simp [bit_def, Set.indicator_apply]
  rw [hbit, integral_indicator_one (Set.toFinite _).measurableSet,
    hiddenKernel_real_setOf_eq_true]

/-- The conditional mean at a weight coordinate is the hidden activation probability
times the visible bit. -/
@[simp]
theorem condStat_inl (θ : Params ι κ) (v : ι → Bool) (i : κ) (j : ι) :
    condStat θ v (Sum.inl (i, j)) = sigmoid (hiddenField θ v i) * bit v j := by
  simp only [condStat_apply, suffStat_inl, integral_mul_const, integral_bit_hiddenKernel]

/-- The conditional mean at a visible bias coordinate is the observed bit. -/
@[simp]
theorem condStat_inr_inl (θ : Params ι κ) (v : ι → Bool) (j : ι) :
    condStat θ v (Sum.inr (Sum.inl j)) = bit v j := by
  simp [condStat_apply, suffStat_inr_inl]

/-- The conditional mean at a hidden bias coordinate is the hidden activation probability. -/
@[simp]
theorem condStat_inr_inr (θ : Params ι κ) (v : ι → Bool) (i : κ) :
    condStat θ v (Sum.inr (Sum.inr i)) = sigmoid (hiddenField θ v i) := by
  simp only [condStat_apply, suffStat_inr_inr, integral_bit_hiddenKernel]

/-- The model mean of the sufficient statistic can be computed by averaging its conditional
mean over the visible law. -/
theorem integral_suffStat_jointLaw (θ : Params ι κ) :
    (∫ p, suffStat p.1 p.2 ∂jointLaw θ) = ∫ v, condStat θ v ∂visibleLaw θ := by
  rw [jointLaw_eq_compProd, Measure.integral_compProd Integrable.of_finite]
  simp only [condStat_def]

/-- The joint law is the exponential family on pairs of configurations with counting
reference measure and statistic `suffStat`. -/
theorem jointLaw_eq_exponentialFamilyMeasure (θ : Params ι κ) :
    jointLaw θ = exponentialFamilyMeasure Measure.count (fun p ↦ suffStat p.1 p.2) θ := by
  rw [jointLaw_def, gibbs_eq_tilted, exponentialFamilyMeasure_def]
  simp only [one_mul, Function.uncurry_def, energy_eq_neg_inner_suffStat, neg_neg]

/-- Holding the visible configuration fixed gives an exponential family on hidden
configurations with counting reference measure and statistic `suffStat v`. -/
theorem hiddenKernel_eq_exponentialFamilyMeasure (θ : Params ι κ) (v : ι → Bool) :
    hiddenKernel θ v = exponentialFamilyMeasure Measure.count (suffStat v) θ := by
  classical
  have hg : hiddenKernel θ v = gibbs (energy θ v) 1 := by
    refine Measure.ext_of_measureReal_singleton fun h ↦ ?_
    rw [hiddenKernel_real_singleton_eq_exp_div, gibbs_real_singleton]
    simp only [one_mul]
  rw [hg, gibbs_eq_tilted, exponentialFamilyMeasure_def]
  simp only [one_mul, energy_eq_neg_inner_suffStat, neg_neg]

/-- The log mass of a visible configuration is the log partition function with that
configuration fixed minus the full log partition function. -/
theorem log_visibleLaw_real_singleton_eq_sub_logPartition (θ : Params ι κ) (v : ι → Bool) :
    log ((visibleLaw θ).real {v}) =
      logPartition Measure.count (suffStat v) θ -
        logPartition Measure.count (fun p : (ι → Bool) × (κ → Bool) ↦ suffStat p.1 p.2) θ := by
  classical
  have hpos (w : ι → Bool) : 0 < ∑ h, exp (-energy θ w h) :=
    Finset.sum_pos (fun _ _ ↦ exp_pos _) Finset.univ_nonempty
  have htotal : 0 < ∑ w, ∑ h, exp (-energy θ w h) :=
    Finset.sum_pos (fun w _ ↦ hpos w) Finset.univ_nonempty
  rw [visibleLaw_real_singleton, log_div (hpos v).ne' htotal.ne']
  simp_rw [logPartition_def, integral_count, Fintype.sum_prod_type,
    energy_eq_neg_inner_suffStat, neg_neg]

/-- The derivative of the log mass of one visible configuration is represented by its
conditional mean statistic minus the model mean. -/
theorem hasFDerivAt_log_visibleLaw_real_singleton (θ : Params ι κ) (v : ι → Bool) :
    HasFDerivAt (fun η ↦ log ((visibleLaw η).real {v}))
      (innerSL ℝ (condStat θ v - ∫ w, condStat θ w ∂visibleLaw θ)) θ := by
  have hInterior :
      θ ∈ interior (naturalParameterSpace Measure.count (suffStat v)) ∧
        θ ∈ interior (naturalParameterSpace Measure.count
          (fun p : (ι → Bool) × (κ → Bool) ↦ suffStat p.1 p.2)) := by
    constructor <;>
      exact interior_mono (fun η _ ↦ mem_naturalParameterSpace.mpr Integrable.of_finite)
        (by simp : θ ∈ interior (univ : Set (Params ι κ)))
  have hhidden := hasFDerivAt_logPartition hInterior.1
  have hjoint := hasFDerivAt_logPartition hInterior.2
  rw [← hiddenKernel_eq_exponentialFamilyMeasure, ← condStat_def] at hhidden
  rw [← jointLaw_eq_exponentialFamilyMeasure, integral_suffStat_jointLaw] at hjoint
  rw [funext (fun η ↦ log_visibleLaw_real_singleton_eq_sub_logPartition η v), map_sub]
  exact hhidden.sub hjoint

/-- The derivative of the average visible log-likelihood is represented by the data mean
minus the model mean of the conditional sufficient statistic. -/
theorem hasFDerivAt_integral_log_visibleLaw (θ : Params ι κ) (q : Measure (ι → Bool))
    [IsProbabilityMeasure q] :
    HasFDerivAt (fun η ↦ ∫ v, log ((visibleLaw η).real {v}) ∂q)
      (innerSL ℝ ((∫ v, condStat θ v ∂q) - ∫ v, condStat θ v ∂visibleLaw θ)) θ := by
  classical
  let modelMean := ∫ v, condStat θ v ∂visibleLaw θ
  have hmean :
      (∫ v, condStat θ v - modelMean ∂q) = (∫ v, condStat θ v ∂q) - modelMean := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul]
  rw [← hmean]
  simp_rw [integral_fintype (μ := q) Integrable.of_finite, map_sum, map_smul]
  exact HasFDerivAt.fun_sum fun v _ ↦
    (hasFDerivAt_log_visibleLaw_real_singleton θ v).const_mul (q.real {v})

/-- **A machine is a critical point of its own likelihood**: under the data law `visibleLaw θ`
the average visible log-likelihood has derivative zero at `θ`. -/
theorem hasFDerivAt_integral_log_visibleLaw_self (θ : Params ι κ) :
    HasFDerivAt (fun η ↦ ∫ v, log ((visibleLaw η).real {v}) ∂visibleLaw θ)
      (0 : Params ι κ →L[ℝ] ℝ) θ := by
  simpa using hasFDerivAt_integral_log_visibleLaw θ (visibleLaw θ)

end TauCeti.RestrictedBoltzmannMachine
