/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Approximation by test functions of integral zero

Let `E` and `F` be finite-dimensional real normed spaces and `Ω` an open subset of `E`
of finite measure. For `1 ≤ p < ∞`, integration on Lᵖ(Ω, F) is continuous. Its kernel
is a closed subspace of finite codimension, so the dense range of the test functions
meets it in a dense subspace. This lets estimates for the
divergence equation on compactly supported smooth data pass to the whole compatible subspace.
-/

public section

open MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ∞}

/-- Let `E` and `F` be finite-dimensional real normed spaces and `Ω` an open subset of `E`
of finite measure. For `1 ≤ p < ∞`, mean-zero `F`-valued test functions on `Ω` are dense
in the mean-zero subspace of Lᵖ(Ω, F). -/
theorem exists_integral_eq_zero_dist_lt [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [IsFiniteMeasure (μ.restrict Ω)] (hp : p ≠ ∞) {q : Lp F p (μ.restrict Ω)}
    (hq : ∫ x in Ω, q x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓^{n}(Ω, F), (∫ x, φ x ∂μ) = 0 ∧ dist (ambientToLp ℝ p (μ.restrict Ω) φ) q < ε := by
  have := FiniteDimensional.completeSpace ℝ F
  let T : 𝓓^{n}(Ω, F) →L[ℝ] Lp F p (μ.restrict Ω) := ambientToLp ℝ p (μ.restrict Ω)
  have hd : DenseRange T := by
    have hd (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
        (he : (μ.restrict Ω).restrict Ω = ν) :
        DenseRange (ambientToLp ℝ p ν : 𝓓^{n}(Ω, F) →L[ℝ] Lp F p ν) := by
      subst ν
      exact denseRange_ambientToLp_restrict hp
    exact hd _ (Measure.restrict_restrict_of_subset Subset.rfl)
  let I : Lp F p (μ.restrict Ω) →L[ℝ] F := univ.setIntegralLp (measure_lt_top _ _)
  have : FiniteDimensional ℝ (_ ⧸ I.ker) := I.toLinearMap.quotKerEquivRange.symm.finiteDimensional
  have hmem : q ∈ closure ((I.ker ⊓ T.range : Submodule ℝ _) : Set _) := by
    rw [Submodule.closure_inf_eq_of_dense (D := T.range) I.isClosed_ker hd]
    simp [I, hq]
  obtain ⟨_, ⟨hzero, φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨φ, ?_, (dist_comm ..).trans_lt hdist⟩
  simpa [I, T] using hzero

end TestFunction
