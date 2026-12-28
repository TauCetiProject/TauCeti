/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Dynamics.HardSphere.GrandCanonical.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series
import TauCeti.Dynamics.HardSphere.Configurations.Integral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The grand canonical ideal gas

For the diameter `ε = 0` the particles of the grand canonical ensemble
`TauCeti.HardSphere.grandCanonical` do not see each other. Let `f` be a one-particle density with
`m = ∫ f < ∞`. Then the partition function is `exp (μ m)`, and the number of particles has a Poisson
law with the mean `μ m`. If moreover `μ ≠ 0` and `m > 0`, then every number `N` of particles has
positive probability, and given that there are `N` particles, they are independent and each has the
law with the density `f / m`. For `m = 0` there are no particles, and the conditional measure for
`N ≠ 0` is `0`. The same holds for `ε < 0`, where the hard-core condition is also void.

## Main results

* `TauCeti.HardSphere.partitionFunction_of_nonpos`: the partition function of the ideal gas.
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

/-- **The partition function of the ideal gas** is `exp (μ ∫ f)`, for a density `f` with a finite
integral and `ε ≤ 0`. -/
theorem partitionFunction_of_nonpos (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (hε : ε ≤ 0)
    (μ : ℝ≥0) :
    partitionFunction ε μ f = ENNReal.ofReal (Real.exp (μ * (∫⁻ z, f z).toReal)) := by
  rw [partitionFunction_def, ← ENNReal.tsum_ofReal_pow_div_factorial (by positivity)]
  refine tsum_congr fun N ↦ ?_
  rw [setLIntegral_hardCoreSet_prod_of_nonpos hf hε, ENNReal.ofReal_mul μ.coe_nonneg,
    ENNReal.ofReal_toReal hfi, ENNReal.ofReal_coe_nnreal, mul_pow, ENNReal.mul_div_right_comm]

/-- The mass of the event that the ideal gas has `N` particles. -/
private theorem grandCanonical_preimage_fst_of_nonpos (hf : AEMeasurable f) (hε : ε ≤ 0) (μ : ℝ≥0)
    (N : ℕ) : grandCanonical ε μ f (Sigma.fst ⁻¹' {N}) =
      (μ : ℝ≥0∞) ^ N / N ! / partitionFunction ε μ f * (∫⁻ z, f z) ^ N := by
  rw [grandCanonical_preimage_fst_of_measurableSet μ f
    (by rw [hardCoreSet_eq_univ_of_nonpos hε]; exact .univ),
    setLIntegral_hardCoreSet_prod_of_nonpos hf hε, ENNReal.mul_div_right_comm]

private theorem ofReal_poisson_eq (μ m : ℝ≥0) (N : ℕ) :
    ENNReal.ofReal (Real.exp (-(μ * m : ℝ≥0)) * (μ * m : ℝ≥0) ^ N / N !) =
      (μ : ℝ≥0∞) ^ N / N ! / ENNReal.ofReal (Real.exp (μ * m)) * m ^ N := by
  have h : Real.exp (-(μ * m : ℝ≥0)) * (μ * m : ℝ≥0) ^ N / N ! =
      (μ : ℝ) ^ N / N ! / Real.exp (μ * m) * (m : ℝ) ^ N := by
    rw [NNReal.coe_mul, Real.exp_neg]
    ring
  rw [h, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_pow]

/-- **The number of particles of the ideal gas has a Poisson law** with the mean `μ ∫ f`,
for a density `f` with a finite integral and `ε ≤ 0`. -/
theorem map_fst_grandCanonical_of_nonpos (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞)
    (hε : ε ≤ 0) (μ : ℝ≥0) :
    (grandCanonical ε μ f).map Sigma.fst = poissonMeasure (μ * (∫⁻ z, f z).toNNReal) := by
  refine Measure.ext_of_singleton fun N ↦ ?_
  rw [Measure.map_apply TauCeti.measurable_sigmaFst (measurableSet_singleton N),
    grandCanonical_preimage_fst_of_nonpos hf hε, partitionFunction_of_nonpos hf hfi hε,
    poissonMeasure_singleton, ofReal_poisson_eq, ENNReal.coe_toNNReal hfi,
    ENNReal.coe_toNNReal_eq_toReal]

/-- **Every number of particles has positive mass** in the ideal gas with `μ ≠ 0` and
`0 < ∫ f < ∞`, so conditioning on the number of particles is not void. -/
theorem grandCanonical_preimage_fst_pos_of_nonpos (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞)
    (hf0 : ∫⁻ z, f z ≠ 0) (hε : ε ≤ 0) (hμ : μ ≠ 0) (N : ℕ) :
    0 < grandCanonical ε μ f (Sigma.fst ⁻¹' {N}) := by
  rw [grandCanonical_preimage_fst_of_nonpos hf hε, pos_iff_ne_zero]
  refine mul_ne_zero ?_ (pow_ne_zero N hf0)
  simp [ENNReal.div_eq_zero_iff, hμ, partitionFunction_ne_top hf hfi ε μ]

-- Without density there are no particles, and both sides are `0` for `N ≠ 0`.
private theorem cond_grandCanonical_of_lintegral_eq_zero (hf : AEMeasurable f)
    (hf0 : ∫⁻ z, f z = 0) (N : ℕ) :
    (grandCanonical ε μ f)[|Sigma.fst ⁻¹' {N}] =
      (Measure.pi fun _ : Fin N ↦ volume.withDensity fun z ↦ f z / ∫⁻ z, f z).map (Sigma.mk N) := by
  have hm : MeasurableSet (Sigma.fst ⁻¹' {N} : Set (Σ N : ℕ, Fin N → X × V)) :=
    TauCeti.measurableSet_preimage_sigmaFst
  rw [grandCanonical_eq_dirac hf (by rw [hf0, mul_zero])]
  rcases eq_or_ne N 0 with rfl | hN
  · rw [ProbabilityTheory.cond, Measure.pi_of_empty _ Fin.elim0,
      Measure.map_dirac' (TauCeti.measurable_sigmaMk 0), Measure.dirac_apply_of_mem rfl, inv_one,
      one_smul, Measure.restrict_eq_self_of_ae_mem]
    exact (ae_dirac_iff hm).2 rfl
  · have h : (volume : Measure (X × V)).withDensity (fun z ↦ f z / ∫⁻ z, f z) = 0 := by
      rw [withDensity_eq_zero_iff (hf.div_const _)]
      filter_upwards [(lintegral_eq_zero_iff' hf).1 hf0] with z hz
      simp [hz]
    have : NeZero N := ⟨hN⟩
    rw [h, Measure.pi_eq_zero_of_eq_zero (k := 0) rfl, Measure.map_zero]
    refine cond_eq_zero_of_meas_eq_zero ?_
    rw [Measure.dirac_apply' _ hm]
    simp [hN.symm]

/-- **The particles of the ideal gas are independent.** Let `μ ≠ 0`, let the integral of `f` be
finite, and let `ε ≤ 0`. Given that there are `N` particles, they are independent, each with the
density `f / ∫ f`. For `∫ f = 0` and `N ≠ 0` both sides are `0`. -/
theorem cond_grandCanonical_of_nonpos (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (hε : ε ≤ 0)
    (hμ : μ ≠ 0) (N : ℕ) :
    (grandCanonical ε μ f)[|Sigma.fst ⁻¹' {N}] =
      (Measure.pi fun _ : Fin N ↦ volume.withDensity fun z ↦ f z / ∫⁻ z, f z).map (Sigma.mk N) := by
  by_cases hf0 : ∫⁻ z, f z = 0
  · exact cond_grandCanonical_of_lintegral_eq_zero hf hf0 N
  set m := ∫⁻ z, f z
  set c : ℝ≥0∞ := (μ : ℝ≥0∞) ^ N / N ! / partitionFunction ε μ f with hc
  have hZ := partitionFunction_ne_top hf hfi ε μ
  have hc0 : c ≠ 0 := by
    simp [hc, ENNReal.div_eq_zero_iff, hμ, hZ]
  have hct : c ≠ ∞ := ENNReal.div_ne_top (ENNReal.div_ne_top (by simp)
    (by simp [Nat.factorial_ne_zero])) (partitionFunction_ne_zero ε μ f)
  -- the component with `N` particles has the density `c ∏ᵢ f (zᵢ)`
  have hcomp : (grandCanonical ε μ f).restrict (Sigma.fst ⁻¹' {N}) =
      c • (volume.withDensity fun Z : Fin N → X × V ↦ ∏ i, f (Z i)).map (Sigma.mk N) := by
    rw [← range_sigmaMk, ← (TauCeti.measurableEmbedding_sigmaMk N).map_comap,
      comap_sigmaMk_grandCanonical,
      ← Measure.map_smul _ (TauCeti.measurable_sigmaMk N).aemeasurable, ← withDensity_smul' _ _ hct]
    congr 2
    ext Z
    simp only [grandCanonicalDensity_def, hardCoreSet_eq_univ_of_nonpos hε, indicator_univ,
      Pi.smul_apply, smul_eq_mul, hc, div_eq_mul_inv]
    ring
  -- the product law has the density `(m ^ N)⁻¹ ∏ᵢ f (zᵢ)`
  have hm0 : (m ^ N)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (pow_ne_zero N hf0)
  have hpi : Measure.pi (fun _ : Fin N ↦ (volume : Measure (X × V)).withDensity fun z ↦ f z / m) =
      (m ^ N)⁻¹ • volume.withDensity fun Z : Fin N → X × V ↦ ∏ i, f (Z i) := by
    have : IsFiniteMeasure ((volume : Measure (X × V)).withDensity fun z ↦ f z / m) :=
      isFiniteMeasure_withDensity (by
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const'' _ hf]
        exact ENNReal.mul_ne_top hfi (ENNReal.inv_ne_top.2 hf0))
    rw [TauCeti.pi_withDensity₀ _ fun _ ↦ hf.div_const m, ← withDensity_smul' _ _ hm0]
    congr 1
    ext Z
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Pi.smul_apply, smul_eq_mul, ENNReal.inv_pow]
    ring
  have hscalar : (c * m ^ N)⁻¹ * c = (m ^ N)⁻¹ := by
    rw [ENNReal.mul_inv (.inl hc0) (.inl hct), mul_right_comm, ENNReal.inv_mul_cancel hc0 hct,
      one_mul]
  rw [ProbabilityTheory.cond, hcomp, hpi, grandCanonical_preimage_fst_of_nonpos hf hε, smul_smul,
    hscalar, Measure.map_smul _ (TauCeti.measurable_sigmaMk N).aemeasurable]

end TauCeti.HardSphere
