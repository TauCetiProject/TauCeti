/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Norming
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Tight

/-!
# Scalar tests for convergence in measure under tightness

If the laws of the differences `f i - g` are uniformly tight in a real or complex normed
space, convergence in measure to `g` can be tested separately by every continuous linear
functional. The exceptional sets and rates of convergence may depend on the functional.
No completeness or separability assumption on the target, and no finiteness assumption on
the underlying measure, is needed.

On a compact set, finitely many functionals detect vectors outside a given norm ball.
The resulting finite union bound upgrades the scalar tests to norm convergence in measure.
This is the tightness step in the passage from scalar to vector convergence of independent
symmetric series.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §6.4, proof of Theorem 6.4.5.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory.IsTightMeasureSet

variable {𝕜 E Ω ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {f : ι → Ω → E} {g : Ω → E} {l : Filter ι}

variable (𝕜) in
/-- Under uniform tightness of the difference laws, convergence in measure in norm is
equivalent to convergence in measure against every continuous linear functional.
Only the differences need to be almost everywhere measurable. -/
theorem tendstoInMeasure_iff_dual
    (ht : IsTightMeasureSet (range fun i ↦ μ.map (fun ω ↦ f i ω - g ω)))
    (hf : ∀ i, AEMeasurable (fun ω ↦ f i ω - g ω) μ) :
    TendstoInMeasure μ f l g ↔
      ∀ φ : StrongDual 𝕜 E,
        TendstoInMeasure μ (fun i ω ↦ φ (f i ω)) l (fun ω ↦ φ (g ω)) := by
  classical
  refine ⟨fun h φ ↦ h.uniformContinuous_comp φ.uniformContinuous, fun h ↦ ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨K, hK, hKt⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht (δ / 2) hδhalf
  obtain ⟨s, -, hs⟩ := hK.exists_finset_dual_detect_norm 𝕜 (half_lt_self hε)
  have hsum : Tendsto
      (fun i ↦ ∑ φ ∈ s, μ {ω | ε / 2 ≤ ‖φ (f i ω) - φ (g ω)‖}) l (𝓝 0) := by
    simpa using tendsto_finsetSum s
      (fun φ _ ↦ tendstoInMeasure_iff_norm.1 (h φ) (ε / 2) (half_pos hε))
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsum (δ / 2) hδhalf] with i hi
  have htail : μ ((fun ω ↦ f i ω - g ω) ⁻¹' Kᶜ) ≤ δ / 2 := by
    rw [← Measure.map_apply_of_aemeasurable (hf i) hK.measurableSet.compl]
    exact hKt _ (mem_range_self i)
  have hcover : {ω | ε ≤ ‖f i ω - g ω‖} ⊆
      (fun ω ↦ f i ω - g ω) ⁻¹' Kᶜ ∪
        ⋃ φ ∈ s, {ω | ε / 2 ≤ ‖φ (f i ω) - φ (g ω)‖} := by
    intro ω hω
    by_cases hmem : f i ω - g ω ∈ K
    · obtain ⟨φ, hφ, hlt⟩ := hs _ hmem hω
      simp only [map_sub] at hlt
      exact Or.inr (mem_iUnion.2 ⟨φ, mem_iUnion.2 ⟨hφ, hlt.le⟩⟩)
    · exact Or.inl hmem
  calc
    μ {ω | ε ≤ ‖f i ω - g ω‖} ≤
        μ ((fun ω ↦ f i ω - g ω) ⁻¹' Kᶜ) +
          μ (⋃ φ ∈ s, {ω | ε / 2 ≤ ‖φ (f i ω) - φ (g ω)‖}) :=
      (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ δ / 2 + ∑ φ ∈ s, μ {ω | ε / 2 ≤ ‖φ (f i ω) - φ (g ω)‖} :=
      add_le_add htail (measure_biUnion_finset_le _ _)
    _ ≤ δ := (add_le_add le_rfl hi).trans_eq (ENNReal.add_halves δ)

end MeasureTheory.IsTightMeasureSet
