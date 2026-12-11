/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.FreeEnergyLowerBound
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-!
# Large deviation lower bounds for beta-gas empirical measures

For `N` particles the beta-gas weight is `w(x) = exp (-(β N / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ| ^ β`.
This file proves the lower-bound half of the large deviation estimates at speed `N²` for the law
of the empirical measure `L_N` under the unnormalized gas (Anderson–Guionnet–Zeitouni,
Theorem 2.6.1), at every probability measure `μ` with a bounded density for which `V` and the
pair logarithm are integrable, when the kernel `(V(x) + V(y)) / 2 - log |x - y|` is bounded
below: every neighbourhood `U` of `μ` satisfies

`liminf N⁻² log ∫_{L_N ∈ U} w ≥ -(β / 2) (∫ V dμ - ∫∫ log |x - y| dμ dμ)`.

The configurations near `μ` are sampled rather than constructed. Under the product law `μ^⊗N`
the empirical measure of the sample concentrates at `μ`
(`TauCeti.Probability.tendsto_pi_empiricalMeasureOfFintype_preimage_nhds`), so the sets
`A_N = {L_N ∈ U}` have probability tending to one, and Gibbs' lower bound on such sets
(`TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight`) gives the rate.

Reaching an arbitrary measure of finite energy needs an approximation by measures with bounded
densities whose energies converge, which is not done here. The matching upper bounds are in
`TauCeti.Probability.Distributions.BetaGas.LargeDeviationUpperBound`.

## Main results

* `TauCeti.Probability.le_liminf_betaGasWeight_of_mem_nhds`: the local lower bound at a measure
  with a bounded density, in terms of its weighted logarithmic energy.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1, Theorem 2.6.1 and its proof, pp. 73–79.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- **Local lower bound at a measure with a bounded density.** Let `V` have kernel bounded below
and let a probability measure `μ ≤ c • volume`, for a finite `c`, integrate `V` and the pair
logarithm. Then every neighbourhood `U` of `μ` has, under the law of the empirical measure of the
unnormalized beta gas of `N = n + 1` particles, liminf rate at speed `N²` at least
`-(β / 2) E_V(μ)`. -/
theorem le_liminf_betaGasWeight_of_mem_nhds {μ : ProbabilityMeasure ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : (μ : Measure ℝ) ≤ c • volume) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (hV : Integrable V μ)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ).toMeasure)
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) :
    ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop := by
  have : NullSingletonClass (μ : Measure ℝ) :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hμ)
  have hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (measure_eq_zero_iff_ae_notMem.mp
      (Measure.prod_graph_eq_zero (ν := μ.toMeasure) measurable_id)).mono fun _ hz h ↦ hz h.symm
  rw [logarithmicEnergy_eq_integral_sub μ ha hV hlog hne, ← EReal.coe_mul]
  rw [ProbabilityMeasure.toMeasure_prod] at hlog ⊢
  set A : ∀ n : ℕ, Set (Fin (n + 1) → ℝ) := fun _ ↦ empiricalMeasureOfFintype ⁻¹' interior U
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (isOpen_interior.preimage continuous_empiricalMeasureOfFintype).measurableSet
  have hA1 := tendsto_pi_empiricalMeasureOfFintype_preimage_nhds μ
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
  refine (le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight hc hμ hV hlog hA hA1).trans
    (ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦ ?_))
  rw [← withDensity_apply _ (hA n)]
  exact (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable _).trans
    (measure_mono interior_subset)

end TauCeti.Probability
