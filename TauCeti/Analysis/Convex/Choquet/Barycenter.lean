/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Barycenters of probability measures on compact convex sets

Let `K` be a compact convex set in a real vector space `V` with a topology. Every probability
measure `μ` on `K` has a barycenter in `K`: a point `x ∈ K` with `φ x = ∫ φ dμ` for every continuous
linear functional `φ` on `V`. Neither local convexity nor completeness of `V` is assumed, so the
barycenter need not be a Bochner integral. It is unique as soon as the continuous linear functionals
separate the points of `V`.

## Main results

* `IsCompact.exists_forall_apply_eq_integral`: existence of the barycenter.
* `IsCompact.integrable_strongDual`: a continuous linear functional is integrable for every finite
  measure on a compact set.

## References

* R. R. Phelps, *Lectures on Choquet's Theorem*, second edition, Lecture Notes in Mathematics 1757,
  Springer, 2001, Proposition 1.1.
-/

public section

open MeasureTheory Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {K : Set V}
  [MeasurableSpace K] [OpensMeasurableSpace K]

/-- A continuous linear functional is integrable for every finite measure on a compact set. -/
theorem IsCompact.integrable_strongDual (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (φ : StrongDual ℝ V) : Integrable (fun y : K ↦ φ y) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact (φ.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Existence of barycenters.** Every probability measure `μ` on a compact convex set `K` has a
barycenter `x ∈ K`: `φ x = ∫ φ dμ` for every continuous linear functional `φ`. -/
theorem IsCompact.exists_forall_apply_eq_integral (hK : IsCompact K) (hKc : Convex ℝ K)
    (μ : Measure K) [IsProbabilityMeasure μ] :
    ∃ x ∈ K, ∀ φ : StrongDual ℝ V, φ x = ∫ y, φ y ∂μ := by
  have hfin (s : Finset (StrongDual ℝ V)) :
      (K ∩ ⋂ φ ∈ s, {x | φ x = ∫ y, φ y ∂μ}).Nonempty := by
    let T : V →L[ℝ] (s → ℝ) := ContinuousLinearMap.pi fun φ ↦ φ.val
    have hint : Integrable (fun y : K ↦ T y) μ :=
      Integrable.of_eval fun φ ↦ hK.integrable_strongDual μ φ.val
    obtain ⟨x, hxK, hx⟩ := (hKc.linear_image T.toLinearMap).integral_mem
      (hK.image T.continuous).isClosed (.of_forall fun y : K ↦ mem_image_of_mem T y.property) hint
    refine ⟨x, hxK, mem_iInter₂.2 fun φ hφ ↦ ?_⟩
    calc φ x = (∫ y : K, T y ∂μ) ⟨φ, hφ⟩ := congrFun hx ⟨φ, hφ⟩
      _ = ∫ y : K, φ y ∂μ := eval_integral (fun ψ : s ↦ hK.integrable_strongDual μ ψ.val) ⟨φ, hφ⟩
  obtain ⟨x, hxK, hx⟩ := hK.inter_iInter_nonempty
    (fun φ : StrongDual ℝ V ↦ {x | φ x = ∫ y, φ y ∂μ})
    (fun φ ↦ isClosed_eq φ.continuous continuous_const) hfin
  exact ⟨x, hxK, mem_iInter.1 hx⟩
