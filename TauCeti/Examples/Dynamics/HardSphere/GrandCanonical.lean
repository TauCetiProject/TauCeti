/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.GrandCanonical.IdealGas
import TauCeti.Dynamics.HardSphere.Configurations.Integral
import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# Checks for the grand canonical ensemble of hard spheres

* **The ideal gas.** For `ε = 0`, `μ = 2` and `∫ f = 1` the partition function is `e ^ 2`, and there
  is one particle with the probability `2 e ^ (-2)`.
* **One site.** If the position space is a point, spheres of positive diameter exclude each other
  completely. The partition function is `1 + μ ∫ f`, so its lower bound is attained. For
  `μ ∫ f < ∞` the site is occupied with the probability `μ ∫ f / (1 + μ ∫ f)`, which is Langmuir's
  isotherm. For `0 < μ ∫ f < ∞` the number of particles has no Poisson law.
* **No density.** For `f = 0` there are no particles.
* **The factor `1 / N!` is needed.** Without it the series diverges for the ideal gas with
  `μ ∫ f = 1`.
-/

public section

open HardSphere TauCeti.HardSphere MeasureTheory Set
open scoped ENNReal NNReal Nat

namespace TauCeti.Examples.GrandCanonical

section IdealGas

variable {X V : Type*} [PseudoMetricSpace X] [MeasureSpace X] [MeasureSpace V]
  [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)] {f : X × V → ℝ≥0∞}

/-- **Check: the ideal gas** with `μ = 2` and `∫ f = 1` has the partition function `e ^ 2`. -/
theorem partitionFunction_zero_two (hf : AEMeasurable f) (h : ∫⁻ z, f z = 1) :
    partitionFunction 0 2 f = ENNReal.ofReal (Real.exp 2) := by
  rw [partitionFunction_of_nonpos hf (by simp [h]) le_rfl, h]
  simp

/-- **Check: the ideal gas** with `μ = 2` and `∫ f = 1` has one particle with the probability
`2 e ^ (-2)`. -/
theorem grandCanonical_zero_two_one
    (hf : AEMeasurable f) (h : ∫⁻ z, f z = 1) :
    grandCanonical 0 2 f (Sigma.fst ⁻¹' {1}) = ENNReal.ofReal (2 * Real.exp (-2)) := by
  rw [← Measure.map_apply TauCeti.measurable_sigmaFst (measurableSet_singleton 1),
    map_fst_grandCanonical_of_nonpos hf (by simp [h]) le_rfl, h,
    ProbabilityTheory.poissonMeasure_singleton]
  simp [mul_comm]

/-- **Check: no density.** For `f = 0` there are no particles. -/
theorem grandCanonical_zero_density (ε : ℝ)
    (μ : ℝ≥0) :
    grandCanonical ε μ (0 : X × V → ℝ≥0∞) = Measure.dirac ⟨0, Fin.elim0⟩ :=
  grandCanonical_eq_dirac aemeasurable_const (by simp) ε

/-- **Check: the factor `1 / N!` is needed.** Without it the series for the ideal gas diverges, here
for `μ = 1` and `∫ f = 1`. -/
theorem tsum_without_factorial (hf : AEMeasurable f) (h : ∫⁻ z, f z = 1) :
    ∑' N : ℕ, ((1 : ℝ≥0) : ℝ≥0∞) ^ N * ∫⁻ Z in hardCoreSet 0 N, ∏ i, f (Z i) = ∞ := by
  simp [setLIntegral_hardCoreSet_prod_of_nonpos hf le_rfl, h]

end IdealGas

section OneSite

variable {X V : Type*} [PseudoMetricSpace X] [Subsingleton X] {ε : ℝ}
  [MeasureSpace X] [MeasureSpace V]

/-- **Check: one site.** The partition function is `1 + μ ∫ f`, the lower bound. -/
theorem partitionFunction_of_subsingleton (hε : 0 < ε) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) :
    partitionFunction ε μ f = 1 + μ * ∫⁻ z, f z := by
  refine le_antisymm ?_ (one_add_le_partitionFunction ε μ f)
  rw [partitionFunction_def, ← sum_range_two_partitionFunction ε, tsum_eq_sum fun N hN ↦ ?_]
  rw [hardCoreSet_eq_empty_of_subsingleton hε (not_lt.1 (by simpa using hN))]
  simp

/-- **Check: one site** is occupied with the mass `μ ∫ f / (1 + μ ∫ f)`, a probability if
`μ ∫ f < ∞`. -/
theorem grandCanonical_one_of_subsingleton (hε : 0 < ε) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) :
    grandCanonical ε μ f (Sigma.fst ⁻¹' {1}) = μ * (∫⁻ z, f z) / (1 + μ * ∫⁻ z, f z) := by
  rw [grandCanonical_preimage_fst_of_measurableSet μ f
    (by rw [hardCoreSet_eq_univ_of_le_one le_rfl]; exact .univ),
    partitionFunction_of_subsingleton hε, setLIntegral_hardCoreSet_one]
  simp

end OneSite

end TauCeti.Examples.GrandCanonical
