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

Let `Ω` be an open set of finite measure in a finite-dimensional real normed space and
`F` a real Banach space. For `1 ≤ p < ∞`, integration on Lᵖ(Ω, F) is continuous. A fixed
scalar test of integral one lets us correct the integral of each approximant without
changing its mean-zero limit. If all tests already have integral zero, no correction
is needed. This lets estimates for the divergence equation on compactly supported
smooth data pass to the whole compatible subspace.
-/

public section

open Filter MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal Topology

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ∞}

/-- Let `E` be a finite-dimensional real normed space, `F` a real Banach space and `Ω` an
open subset of `E` of finite measure. For `1 ≤ p < ∞`, mean-zero `F`-valued test functions
on `Ω` are dense in the mean-zero subspace of Lᵖ(Ω, F). -/
theorem exists_integral_eq_zero_dist_lt [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [IsFiniteMeasure (μ.restrict Ω)] (hp : p ≠ ∞) {q : Lp F p (μ.restrict Ω)}
    (hq : ∫ x in Ω, q x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓^{n}(Ω, F), (∫ x, φ x ∂μ) = 0 ∧ dist (ambientToLp ℝ p (μ.restrict Ω) φ) q < ε := by
  let T : 𝓓^{n}(Ω, F) →L[ℝ] Lp F p (μ.restrict Ω) := ambientToLp ℝ p (μ.restrict Ω)
  have hd : DenseRange T := by
    have hd (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
        (he : (μ.restrict Ω).restrict Ω = ν) :
        DenseRange (ambientToLp ℝ p ν : 𝓓^{n}(Ω, F) →L[ℝ] Lp F p ν) := by
      subst ν
      exact denseRange_ambientToLp_restrict hp
    exact hd _ (Measure.restrict_restrict_of_subset Subset.rfl)
  let I : Lp F p (μ.restrict Ω) →L[ℝ] F := univ.setIntegralLp (measure_lt_top _ _)
  have hI (φ : 𝓓^{n}(Ω, F)) : I (T φ) = ∫ x, φ x ∂μ := by simp [I, T]
  by_cases h : ∀ φ : 𝓓^{n}(Ω, F), (∫ x, φ x ∂μ) = 0
  · obtain ⟨φ, hφ⟩ := hd.exists_dist_lt q hε
    exact ⟨φ, h φ, (dist_comm ..).trans_lt hφ⟩
  -- A functional taking the nonzero integral to one gives a normalized scalar test.
  obtain ⟨χ, hχ⟩ := not_forall.mp h
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hχ
  let ψ := postcompCLM ℓ χ
  have hψ : (∫ x, ψ x ∂μ) = 1 := by
    simp only [ψ, postcompCLM_apply, Function.comp_apply]
    exact (ℓ.integral_comp_comm (Integrable.of_integral_ne_zero hχ)).trans hℓ
  let C (a : F) := postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ a) ψ
  have hC (a : F) : I (T (C a)) = a := by
    rw [hI]
    simp only [C, postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [integral_smul_const, hψ, one_smul]
  have hlim : Tendsto (fun f ↦ T (C (I f))) (𝓝 q) (𝓝 0) := by
    have hi : Tendsto I (𝓝 q) (𝓝 0) := by simpa [I, hq] using I.continuous.tendsto q
    refine squeeze_zero_norm (a := fun f ↦ ‖I f‖ * ‖ambientToLp ℝ p (μ.restrict Ω) ψ‖)
      (fun f ↦ norm_ambientToLp_le_mul fun x ↦ ?_) ?_
    · simp [C, norm_smul, mul_comm]
    · simpa using hi.norm.mul_const ‖ambientToLp ℝ p (μ.restrict Ω) ψ‖
  have hP : Tendsto (fun f ↦ f - T (C (I f))) (𝓝 q) (𝓝 q) := by
    simpa using tendsto_id.sub hlim
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := ((mem_closure_iff_frequently.mp (hd q)).and_eventually
    (Metric.tendsto_nhds.mp hP ε hε)).exists
  refine ⟨φ - C (I (T φ)), ?_, ?_⟩
  · rw [← hI, map_sub, map_sub, hC, sub_self]
  · rw [map_sub]
    exact hφ

end TestFunction
