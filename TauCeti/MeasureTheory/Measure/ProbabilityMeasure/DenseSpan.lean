/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Dense families of tests for probability measures

On a compact space, convergence on a family with dense complex linear span implies weak
convergence. A test equal to one has the same integral for every probability measure.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A family with dense complex linear span tests weak convergence of probabilities. -/
theorem tendsto_probability_iff_of_dense_span {ι γ : Type*} {l : Filter γ}
    {p : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (φ : ι → C(X, ℂ)) (hd : (Submodule.span ℂ (range φ)).topologicalClosure = ⊤) :
    Tendsto p l (𝓝 μ) ↔ ∀ k, Tendsto (fun n ↦ ∫ x, φ k x ∂(p n : Measure X)) l
      (𝓝 (∫ x, φ k x ∂(μ : Measure X))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  refine ⟨fun h k ↦ h (BoundedContinuousFunction.mkOfCompact (φ k)), fun h f ↦ ?_⟩
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  let I (ρ : ProbabilityMeasure X) : C(X, ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).continuousMapIntegralCLM
      (integrable_const (μ := (ρ : Measure X)) (1 : ℂ))
  have eval (ρ : ProbabilityMeasure X) (v : C(X, ℂ)) :
      I ρ v = ∫ x, v x ∂(ρ : Measure X) := by
    simp [I, ContinuousLinearMap.mul_apply']
  have bound (ρ : ProbabilityMeasure X) : ‖I ρ‖ ≤ 1 := by
    refine ((ContinuousLinearMap.mul ℂ ℂ).norm_continuousMapIntegralCLM_le
      (integrable_const (μ := (ρ : Measure X)) (1 : ℂ))).trans ?_
    simp [probReal_univ]
  have dense := Submodule.dense_iff_topologicalClosure_eq_top.mpr hd
  obtain ⟨g, hg⟩ := ContinuousLinearMap.exists_tendsto_apply_of_dense_span dense
    (f := fun i ↦ I (p i)) (.of_forall fun i ↦ bound (p i)) (by
      rintro _ ⟨k, rfl⟩
      exact ⟨I μ (φ k), by simpa only [eval] using h k⟩)
  have eq : g = I μ := by
    apply ContinuousLinearMap.ext_on dense
    rintro _ ⟨k, rfl⟩
    exact tendsto_nhds_unique (hg _) (by simpa only [eval] using h k)
  simpa only [eq, eval, BoundedContinuousFunction.coe_toContinuousMap] using
    hg f.toContinuousMap

/-- Dense test integrals determine a probability law when weak limits are unique. -/
theorem probability_ext_of_dense_span [T2Space (ProbabilityMeasure X)] {ι : Type*}
    (φ : ι → C(X, ℂ)) (hd : (Submodule.span ℂ (range φ)).topologicalClosure = ⊤)
    {μ ν : ProbabilityMeasure X}
    (h : ∀ k, (∫ x, φ k x ∂(μ : Measure X)) = ∫ x, φ k x ∂(ν : Measure X)) :
    μ = ν := by
  have ht : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) :=
    (tendsto_probability_iff_of_dense_span φ hd).2 fun k ↦ by
      rw [← h k]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- When the zero test is one and the other target moments vanish, only the latter need testing. -/
theorem tendsto_probability_iff_of_dense_span_nonzero {ι γ : Type*} [Zero ι]
    {l : Filter γ} {p : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (φ : ι → C(X, ℂ)) (hd : (Submodule.span ℂ (range φ)).topologicalClosure = ⊤)
    (h0 : φ 0 = 1) (hμ : ∀ k : ι, k ≠ 0 → (∫ x, φ k x ∂(μ : Measure X)) = 0) :
    Tendsto p l (𝓝 μ) ↔ ∀ k : ι, k ≠ 0 →
      Tendsto (fun n ↦ ∫ x, φ k x ∂(p n : Measure X)) l (𝓝 0) := by
  rw [tendsto_probability_iff_of_dense_span φ hd]
  refine ⟨fun h k hk ↦ by simpa only [hμ k hk] using h k, fun h k ↦ ?_⟩
  by_cases hk : k = 0
  · subst k
    simpa [h0] using (tendsto_const_nhds : Tendsto (fun _ : γ ↦ (1 : ℂ)) l (𝓝 1))
  · simpa only [hμ k hk] using h k hk

end TauCeti
