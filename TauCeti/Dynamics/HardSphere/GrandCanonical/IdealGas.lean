/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Dynamics.HardSphere.GrandCanonical.Basic
import TauCeti.Dynamics.HardSphere.Configurations.Integral
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# The grand canonical ideal gas

For the diameter `ε = 0` the particles of the grand canonical ensemble
`TauCeti.HardSphere.grandCanonical` do not see each other. Let `f` be a one-particle density with
`m = ∫ f < ∞`. Then the partition function is `exp (μ m)`
(`TauCeti.HardSphere.partitionFunction_of_nonpos`), and the number of particles has a Poisson
law with the mean `μ m`. If moreover `μ ≠ 0` and `m > 0`, then every number `N` of particles has
positive probability, and given that there are `N` particles, they are independent and each has the
law with the density `f / m`. For `m = 0` there are no particles, and the conditional measure for
`N ≠ 0` is `0`. The same holds for `ε < 0`, where the hard-core condition is also void.

## Main results

* `TauCeti.HardSphere.map_fst_grandCanonical_of_nonpos`: the Poisson law of the number of particles.
* `TauCeti.HardSphere.grandCanonical_preimage_fst_pos_of_nonpos`: every number of particles has
  positive mass.
* `TauCeti.HardSphere.cond_grandCanonical_of_nonpos`: the conditional law given the number of
  particles.

## References

* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. of Math. **198** (2023);
  arXiv:2008.10403v2, §1.1.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace TauCeti.HardSphere

open _root_.HardSphere

variable {X V : Type*} [PseudoMetricSpace X] [MeasureSpace X] [MeasureSpace V] {ε : ℝ} {μ : ℝ≥0}
  {f : X × V → ℝ≥0∞}

variable [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)]

/-- The mass of the event that the ideal gas has `N` particles. -/
private theorem grandCanonical_preimage_fst_of_nonpos (hf : AEMeasurable f) (hε : ε ≤ 0) (μ : ℝ≥0)
    (N : ℕ) : grandCanonical ε μ f (Sigma.fst ⁻¹' {N}) =
      (μ : ℝ≥0∞) ^ N / N ! / partitionFunction ε μ f * (∫⁻ z, f z) ^ N := by
  rw [grandCanonical_preimage_fst_of_measurableSet μ f
    (by rw [hardCoreSet_eq_univ_of_nonpos hε]; exact .univ),
    setLIntegral_hardCoreSet_prod_of_nonpos hf hε, ENNReal.mul_div_right_comm]

/-- **The number of particles of the ideal gas has a Poisson law** with the mean `μ ∫ f`,
for a density `f` with a finite integral and `ε ≤ 0`. -/
theorem map_fst_grandCanonical_of_nonpos (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞)
    (hε : ε ≤ 0) (μ : ℝ≥0) :
    (grandCanonical ε μ f).map Sigma.fst = poissonMeasure (μ * (∫⁻ z, f z).toNNReal) := by
  refine Measure.ext_of_singleton fun N ↦ ?_
  rw [Measure.map_apply TauCeti.measurable_sigmaFst (measurableSet_singleton N),
    grandCanonical_preimage_fst_of_nonpos hf hε, partitionFunction_of_nonpos hf hfi hε,
    TauCeti.Probability.poissonMeasure_singleton_eq_div, NNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_toNNReal hfi, ENNReal.coe_toNNReal_eq_toReal, mul_pow]
  simp only [div_eq_mul_inv]
  ring

/-- **Every number of particles has positive mass** in the ideal gas with `μ ≠ 0` and
`0 < ∫ f < ∞`, so conditioning on the number of particles is not void. -/
theorem grandCanonical_preimage_fst_pos_of_nonpos (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞)
    (hf0 : ∫⁻ z, f z ≠ 0) (hε : ε ≤ 0) (hμ : μ ≠ 0) (N : ℕ) :
    0 < grandCanonical ε μ f (Sigma.fst ⁻¹' {N}) := by
  rw [grandCanonical_preimage_fst_of_nonpos hf hε, pos_iff_ne_zero]
  refine mul_ne_zero ?_ (pow_ne_zero N hf0)
  simp [ENNReal.div_eq_zero_iff, hμ, partitionFunction_ne_top hf hfi ε μ]

/-- **The particles of the ideal gas are independent.** Let `μ ≠ 0`, let the integral of `f` be
finite, and let `ε ≤ 0`. Given that there are `N` particles, they are independent, each with the
density `f / ∫ f`. For `∫ f = 0` and `N ≠ 0` both sides are `0`. -/
theorem cond_grandCanonical_of_nonpos (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (hε : ε ≤ 0)
    (hμ : μ ≠ 0) (N : ℕ) :
    (grandCanonical ε μ f)[|Sigma.fst ⁻¹' {N}] =
      (Measure.pi fun _ : Fin N ↦ volume.withDensity fun z ↦ f z / ∫⁻ z, f z).map (Sigma.mk N) := by
  have : IsFiniteMeasure ((volume : Measure (X × V)).withDensity f) :=
    isFiniteMeasure_withDensity hfi
  set c : ℝ≥0∞ := (μ : ℝ≥0∞) ^ N / N ! / partitionFunction ε μ f with hc
  have hc0 : c ≠ 0 := by
    simp [hc, ENNReal.div_eq_zero_iff, hμ, partitionFunction_ne_top hf hfi ε μ]
  have hct : c ≠ ∞ := ENNReal.div_ne_top (ENNReal.div_ne_top (by simp)
    (by simp [Nat.factorial_ne_zero])) (partitionFunction_ne_zero ε μ f)
  -- the component with `N` particles is `c` times a product measure
  have hcomp : (grandCanonical ε μ f).restrict (Sigma.fst ⁻¹' {N}) =
      c • (Measure.pi fun _ : Fin N ↦ volume.withDensity f).map (Sigma.mk N) := by
    rw [← range_sigmaMk, ← (TauCeti.measurableEmbedding_sigmaMk N).map_comap,
      comap_sigmaMk_grandCanonical, TauCeti.pi_withDensity₀ _ fun _ ↦ hf,
      ← Measure.map_smul _ (TauCeti.measurable_sigmaMk N).aemeasurable, ← withDensity_smul' _ _ hct]
    congr 2
    ext Z
    simp only [grandCanonicalDensity_def, hardCoreSet_eq_univ_of_nonpos hε, indicator_univ,
      Pi.smul_apply, smul_eq_mul, hc, div_eq_mul_inv]
    ring
  have hfactor : ((volume : Measure (X × V)).withDensity f)[|univ] =
      volume.withDensity fun z ↦ f z / ∫⁻ z, f z := by
    ext s hs
    simp only [div_eq_mul_inv]
    rw [cond_apply .univ, univ_inter, withDensity_apply _ .univ, withDensity_apply _ hs,
      withDensity_apply _ hs, lintegral_mul_const'' _ hf.restrict, Measure.restrict_univ, mul_comm]
  rw [← cond_univ_restrict, hcomp, cond_smul hc0 hct,
    ← (TauCeti.measurableEmbedding_sigmaMk N).map_cond_preimage, preimage_univ,
    ← pi_univ (univ : Set (Fin N)), cond_pi_univ_pi _ fun _ ↦ .univ, hfactor]

end TauCeti.HardSphere
