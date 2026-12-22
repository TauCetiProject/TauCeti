/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.IdentDistrib

/-!
# Tightness from reflected laws

If every reflection `S - 2 • X i` has the law of `S`, tightness of that law gives uniform
tightness of the differences `X i - S`. Indeed, when both `S` and its reflection lie in a
compact set `K`, their negative average lies in the compact set `-(K + K) / 2`.
No independence between the two reflected variables is needed.

Together with scalar tests on compact sets, this turns reflected-limit identities for
independent symmetric series into convergence in measure in norm.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Pointwise

namespace MeasureTheory.IsTightMeasureSet

/-- If `S - 2 • X i` has the law of `S` for every `i` and that law is tight, then the laws
of `X i - S` are uniformly tight. The target may be any Hausdorff topological real vector
space, and the underlying measure need not be finite. -/
theorem range_map_sub_of_reflected_law {Ω E ι : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} {S : Ω → E} {X : ι → Ω → E}
    (ht : IsTightMeasureSet {μ.map S})
    (hX : ∀ i, AEMeasurable (fun ω ↦ X i ω - S ω) μ)
    (hr : ∀ i, IdentDistrib (fun ω ↦ S ω - (2 : ℝ) • X i ω) S μ μ) :
    IsTightMeasureSet (range fun i ↦ μ.map (fun ω ↦ X i ω - S ω)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  obtain ⟨K, hK, hKt⟩ := ht (ε / 2) (ENNReal.half_pos hε.ne')
  let C := (fun x : E ↦ (- (2 : ℝ)⁻¹) • x) '' (K + K)
  have hC : IsCompact C := (hK.add hK).image (by fun_prop)
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [Measure.map_apply_of_aemeasurable (hX i) hC.measurableSet.compl]
  have htail : μ (S ⁻¹' Kᶜ) ≤ ε / 2 := by
    rw [← Measure.map_apply_of_aemeasurable (hr i).aemeasurable_snd hK.measurableSet.compl]
    exact hKt _ (mem_singleton _)
  calc
    _ ≤ μ (S ⁻¹' Kᶜ ∪ (fun ω ↦ S ω - (2 : ℝ) • X i ω) ⁻¹' Kᶜ) := by
      apply measure_mono
      intro ω hω
      by_contra hgood
      simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hgood
      apply hω
      refine ⟨S ω + (S ω - (2 : ℝ) • X i ω),
        ⟨S ω, hgood.1, S ω - (2 : ℝ) • X i ω, hgood.2, rfl⟩, ?_⟩
      module
    _ ≤ μ (S ⁻¹' Kᶜ) + μ ((fun ω ↦ S ω - (2 : ℝ) • X i ω) ⁻¹' Kᶜ) :=
      measure_union_le _ _
    _ = μ (S ⁻¹' Kᶜ) + μ (S ⁻¹' Kᶜ) := by
      rw [(hr i).measure_mem_eq hK.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add htail htail
    _ = ε := ENNReal.add_halves ε

end MeasureTheory.IsTightMeasureSet
