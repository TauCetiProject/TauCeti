/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.PointProcess
public import TauCeti.Probability.PointProcess.Stationary.Intensity
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.MeasureTheory.Measure.Comap

/-!
# Stationary Poisson processes

The law of a Poisson process is determined by its intensity, and the translate of a Poisson
process is a Poisson process with the translated intensity. Hence a Poisson process is stationary
exactly when its intensity is translation invariant. The intensity of a Poisson point process is
finite on compact sets, so on a locally compact, second countable abelian group this means that
the intensity is a constant multiple `γ • ν` of a Haar measure `ν`; on `ℝ^d`, that it is
`γ • volume`.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.isStationary_iff_isAddRightInvariant`: a Poisson
  process is stationary if and only if its intensity is translation invariant.
* `TauCeti.Probability.IsPoissonPointProcess.isStationary_iff`: on a locally compact, second
  countable abelian group, a Poisson process is stationary if and only if its intensity is `γ • ν`
  for some `γ : ℝ≥0`, where `ν` is a Haar measure.
* `TauCeti.Probability.IsPoissonPointProcess.lawIntensity_map`: the law of a Poisson process with
  intensity measure `Λ` has intensity `Λ([0, 1)^d)`.
* `TauCeti.Probability.IsPoissonPointProcess.lawIntensity_map_smul_volume`: the law of the
  stationary Poisson process with intensity measure `c • volume`, for `c : ℝ≥0∞`, has
  intensity `c`.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Proposition 6.1.18, p. 303.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Proposition 8.2, p. 70.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω G : Type*} [MeasurableSpace Ω] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] {P : Measure Ω} {N : Ω → PointMeasure G} {Λ : Measure G}

/-- **Stationary Poisson processes**: a Poisson process is stationary if and only if its intensity
is invariant under every translation `y ↦ y + x`. -/
theorem IsPoissonPointProcess.isStationary_iff_isAddRightInvariant [AddGroup G]
    [IsTopologicalAddGroup G] (h : IsPoissonPointProcess P N Λ) :
    IsStationary P N ↔ Λ.IsAddRightInvariant := by
  refine ⟨fun hst ↦ ?_, fun hΛ ↦ (isStationary_iff_map_vadd h.measurable.aemeasurable).2 fun x ↦ ?_⟩
  · rw [← IsPoissonRandomMeasure.intensity_eq h]
    exact hst.isAddRightInvariant_intensity h.measurable.aemeasurable
  -- The translate `x +ᵥ N` is a Poisson process with intensity `Λ.map (· - x) = Λ`.
  have hx : IsPoissonPointProcess P (fun ω ↦ x +ᵥ N ω) Λ := by
    have h' := IsPoissonRandomMeasure.map h (measurable_sub_const x)
    rw [show Λ.map (· - x) = Λ by simpa only [sub_eq_add_neg] using map_add_right_eq_self Λ (-x)]
      at h'
    simpa only [isPoissonPointProcess_iff, PointMeasure.toMeasure_vadd] using h'
  -- Both laws are determined by the laws of the underlying random measures.
  have hT := PointMeasure.measurable_toMeasure (S := G)
  refine Measure.map_injective_of_comap PointMeasure.measurableSpace_eq_comap ?_
  rw [Measure.map_map hT hx.measurable, Measure.map_map hT h.measurable]
  exact (IsPoissonRandomMeasure.identDistrib hx h).map_eq

/-- **Stationary Poisson processes on a locally compact abelian group**: on a locally compact,
second countable abelian group with a Haar measure `ν`, a Poisson process with intensity `Λ` is
stationary if and only if `Λ = γ • ν` for some `γ : ℝ≥0`. -/
theorem IsPoissonPointProcess.isStationary_iff [AddCommGroup G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (ν : Measure G) [ν.IsAddHaarMeasure]
    (h : IsPoissonPointProcess P N Λ) :
    IsStationary P N ↔ ∃ γ : ℝ≥0, Λ = (γ : ℝ≥0∞) • ν := by
  refine ⟨fun hst ↦ ?_, fun ⟨γ, hγ⟩ ↦ h.isStationary_iff_isAddRightInvariant.2 (hγ ▸ inferInstance)⟩
  -- A compact neighbourhood of `0` has finite intensity and nonempty interior.
  have := h.isFiniteMeasureOnCompacts
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : G)
  have hint := IsPoissonRandomMeasure.intensity_eq h
  rw [← hint]
  exact hst.intensity_eq_smul h.measurable.aemeasurable ν ⟨0, mem_interior_iff_mem_nhds.2 hK0⟩
    (by rw [hint]; exact hK.measure_lt_top.ne)

variable {d : ℕ}
  {N : Ω → PointMeasure (EuclideanSpace ℝ (Fin d))} {Λ : Measure (EuclideanSpace ℝ (Fin d))}

/-- The law of a Poisson process with intensity measure `Λ` has intensity `Λ([0, 1)^d)`. -/
theorem IsPoissonPointProcess.lawIntensity_map (h : IsPoissonPointProcess P N Λ) :
    lawIntensity (P.map N) = Λ (unitCube d) := by
  rw [lawIntensity_def]
  exact (lintegral_map ((Measure.measurable_coe (measurableSet_unitCube d)).comp
    PointMeasure.measurable_toMeasure) h.measurable).trans
    (IsPoissonRandomMeasure.lintegral_apply h (measurableSet_unitCube d))

/-- The law of a stationary Poisson process with intensity measure `c • volume` on `ℝ^d` has
intensity `c`. -/
theorem IsPoissonPointProcess.lawIntensity_map_smul_volume {c : ℝ≥0∞}
    (h : IsPoissonPointProcess P N (c • volume)) : lawIntensity (P.map N) = c := by
  rw [h.lawIntensity_map, smul_apply, volume_unitCube, smul_eq_mul, mul_one]

end TauCeti.Probability
