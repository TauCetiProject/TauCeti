/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Randomized
public import TauCeti.Probability.Distributions.Rademacher.Series
import TauCeti.MeasureTheory.Function.Lp.Unconditional

/-!
# Testing unconditional decompositions by Rademacher series

For pairwise annihilating projections, the finite Rademacher moment test with densely
spanning ranges is equivalent, with the same two constants, to estimates on the sum of the
independently signed series in Bochner Lᵖ. Any realization of independent real signs
works, including for complex projections and uncountable index sets.

In the series formulation, convergence and the lower bound alone characterize
unconditional decompositions. Indeed, the randomized tail controls the error of
deterministic reconstruction, so density follows as well.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, Theorem 4.1.14, pp. 277–279.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.ProjectionFamily

open TauCeti.Probability

variable {ι Ω 𝕜 E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {r : ι → Lp ℝ p μ}

/-- The finite moment test and the two-sided bounds on the Rademacher series agree
for each pair of constants. The finite test requires density of the finite sums of
ranges, whereas the series test implies it. -/
theorem rademacherSeries_bounds_iff [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)
    (hi : iIndepFun (fun i ↦ ⇑(r i)) μ) (hr : ∀ i, HasLaw (r i) rademacherMeasure μ)
    (hp : p ≠ ∞) {A B : ℝ≥0} :
    (∀ x : E, ∃ F : Lp E p μ,
      HasSum (fun i ↦ (toSpanSingleton ℝ (D.component i x)).compLp (r i)) F ∧
        ‖F‖ ≤ A * ‖x‖ ∧ ‖x‖ ≤ B * ‖F‖) ↔
      Dense D.finiteSumsOfRanges ∧
      (∀ (s : Finset ι) (x : E),
        rademacherMoment p.toReal (fun i : s ↦ D.component i x) ≤ A * ‖x‖) ∧
      ∀ x : E, ‖x‖ ≤ B *
        ⨆ s : Finset ι, rademacherMoment p.toReal (fun i : s ↦ D.component i x) := by
  constructor
  · intro h
    have hD := D.unconditional_of_hasSum_of_lower_bound
      (fun i v ↦ (toSpanSingleton ℝ v).compLp (r i)) (fun i ↦ norm_eq_zero.mp (by simp))
      (B := B) fun x ↦ by
        obtain ⟨F, hF, -, hl⟩ := h x
        exact ⟨F, hF, hl⟩
    refine ⟨hD.dense, fun s x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨F, hF, hu, -⟩ := h x
      exact ((hi.isLUB_rademacherMoment_of_hasSum hr hp hF).1
        (Set.mem_range_self s)).trans hu
    · obtain ⟨F, hF, -, hl⟩ := h x
      rwa [(hi.isLUB_rademacherMoment_of_hasSum hr hp hF).iSup_eq]
  · rintro ⟨hd, hu, hl⟩ x
    have hp₁ : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    have hD := D.unconditional_of_dense_of_rademacherMoment_bounds hp₁ hd hu hl
    have := hi.isProbabilityMeasure
    have hsum := (hD.hasSum x).summable.compLp_toSpanSingleton_of_dominated r
      (G := Lp.const p μ (1 : ℝ)) fun i ↦ by
        filter_upwards [(hr i).ae_norm_eq_one_of_rademacherMeasure] with ω hiω
        simp [hiω]
    have hsup := hi.isLUB_rademacherMoment_of_hasSum hr hp hsum.hasSum
    refine ⟨_, hsum.hasSum, hsup.2 ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact hu s x
    · rw [← hsup.iSup_eq]
      exact hl x

/-- On a real or complex Banach space, a family of projections is unconditional
exactly when every Rademacher series of components converges unconditionally in Lᵖ
and its norm controls the original norm uniformly. -/
theorem unconditional_iff_rademacherSeries_lower_bound [RCLike 𝕜] [NormedSpace 𝕜 E]
    (D : ProjectionFamily ι 𝕜 E)
    (hi : iIndepFun (fun i ↦ ⇑(r i)) μ) (hr : ∀ i, HasLaw (r i) rademacherMeasure μ)
    (hp : p ≠ ∞) :
    D.Unconditional ↔ ∃ B : ℝ≥0, ∀ x : E, ∃ F : Lp E p μ,
      HasSum (fun i ↦ (toSpanSingleton ℝ (D.component i x)).compLp (r i)) F ∧
        ‖x‖ ≤ B * ‖F‖ := by
  classical
  constructor
  · intro hD
    have hp₁ : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    obtain ⟨A, B, hu, hl⟩ := hD.exists_rademacherMoment_bounds hp₁
    refine ⟨B, fun x ↦ ?_⟩
    obtain ⟨F, hF, -, hlow⟩ := (D.rademacherSeries_bounds_iff hi hr hp).mpr
      ⟨hD.dense, hu, hl⟩ x
    exact ⟨F, hF, hlow⟩
  · rintro ⟨B, h⟩
    exact D.unconditional_of_hasSum_of_lower_bound
      (fun i v ↦ (toSpanSingleton ℝ v).compLp (r i)) (fun i ↦ norm_eq_zero.mp (by simp)) h

end TauCeti.ProjectionFamily
