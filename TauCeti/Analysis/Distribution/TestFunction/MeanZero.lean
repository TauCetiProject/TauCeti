/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Approximation by test functions of integral zero

On an open set of finite measure, the integral is continuous on Lᵖ. Correcting a test
function by a multiple of a fixed test therefore preserves approximation of mean-zero
data. This lets estimates for the divergence equation on compactly supported smooth
data pass to the whole compatible subspace.
-/

public section

open MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ∞}

/-- Integrating the Lᵖ class of a test function on its domain gives its ambient integral. -/
@[simp]
theorem setIntegral_ambientToLp [IsFiniteMeasureOnCompacts (μ.restrict Ω)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : 𝓓^{n}(Ω, F)) :
    ∫ x in Ω, ambientToLp ℝ p (μ.restrict Ω) φ x ∂μ = ∫ x, φ x ∂μ := by
  rw [integral_congr_ae (coeFn_ambientToLp φ)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ φ.zero_on_compl hx

/-- Mean-zero scalar tests are dense in the mean-zero subspace of Lᵖ on an open set of
finite measure, for every finite exponent at least one and every regular measure. -/
theorem exists_integral_eq_zero_dist_lt [FiniteDimensional ℝ E] [μ.Regular]
    (hp : p ≠ ∞) (hΩ : μ Ω ≠ ∞) {q : Lp ℝ p (μ.restrict Ω)}
    (hq : ∫ x in Ω, q x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓^{n}(Ω, ℝ), (∫ x, φ x ∂μ) = 0 ∧ dist (ambientToLp ℝ p (μ.restrict Ω) φ) q < ε := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ
  let T : 𝓓^{n}(Ω, ℝ) →L[ℝ] Lp ℝ p (μ.restrict Ω) := ambientToLp ℝ p (μ.restrict Ω)
  have hd : DenseRange T := denseRange_ambientToLp_restrict hp
  let I : Lp ℝ p (μ.restrict Ω) →L[ℝ] ℝ := univ.setIntegralLp (measure_lt_top _ _)
  have hI (φ : 𝓓^{n}(Ω, ℝ)) : I (T φ) = ∫ x, φ x ∂μ := by
    simp [I, T]
  by_cases h : ∀ φ, I (T φ) = 0
  · obtain ⟨φ, hφ⟩ := hd.exists_dist_lt q hε
    exact ⟨φ, (hI φ).symm.trans (h φ), by rwa [dist_comm]⟩
  push Not at h
  obtain ⟨ψ, hψ⟩ := h
  let P := fun f ↦ f - (I f / I (T ψ)) • T ψ
  have hc : Continuous P := continuous_id.sub
    ((I.continuous.div_const _).smul continuous_const)
  have hP : P q = q := by simp [P, I, hq]
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := q)) ε hε
  obtain ⟨φ, hφ⟩ := hd.exists_dist_lt q hδ
  refine ⟨φ - (I (T φ) / I (T ψ)) • ψ, ?_, ?_⟩
  · rw [← hI, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hψ, sub_self]
  · rw [map_sub, map_smul]
    rw [dist_comm] at hφ
    simpa only [hP] using h hφ

end TestFunction
