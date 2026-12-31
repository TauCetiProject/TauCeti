/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.PointMeasure
public import TauCeti.Probability.PointProcess.Poisson.Sampling.Tuple

/-!
# The Poisson process as a random finite configuration

For any finite intensity `Λ`, `IsPoissonPointProcess.map_eq_sum_map_ofTuple` expresses the
process law as a mixture of tuple laws. With measurable singletons, the finite set of atoms
of `∑ᵢ δ_{xᵢ}` is the configuration `toConfig x`. Both forget the multiplicity of repeated
points, so the intensity may have atoms.

## Main statement

On a σ-compact standard Borel space, `TauCeti.Probability.map_toFinset_of_isPoissonPointProcess`
shows that the finite set of atoms of a Poisson point process with intensity `μ.restrict W`,
`μ W ≠ ∞`, is measurable and has the law `poissonConfigLaw μ W`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, (6.1) and Remark 6.1.
-/

public section

open MeasureTheory Set
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S}

/-- **The atoms of a Poisson point process.** Let `N` be a Poisson point process on a σ-compact
standard Borel space, with intensity `μ` restricted to a window `W` of finite measure. Then the
finite set of atoms of `N` is measurable and has the Poisson reference law `poissonConfigLaw μ W`.
-/
theorem map_toFinset_of_isPoissonPointProcess [StandardBorelSpace S] [SigmaCompactSpace S]
    {μ : Measure S} {W : Set S} (hW : μ W ≠ ∞) (hN : IsPoissonPointProcess P N (μ.restrict W)) :
    Measurable (fun ω ↦ (N ω).toFinset) ∧
      P.map (fun ω ↦ (N ω).toFinset) = poissonConfigLaw μ W := by
  have hT := PointMeasure.measurable_toFinset (S := S)
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  refine ⟨hT.comp hN.measurable, ?_⟩
  rw [← Function.comp_def PointMeasure.toFinset, ← Measure.map_map hT hN.measurable,
    hN.map_eq_sum_map_ofTuple, Measure.map_sum hT.aemeasurable, poissonConfigLaw_def]
  congr 1
  funext n
  rw [Measure.map_smul _ hT.aemeasurable, Measure.map_map hT PointMeasure.measurable_ofTuple,
    Measure.restrict_apply_univ]
  simp_rw [Function.comp_def, PointMeasure.toFinset_ofTuple]

end TauCeti.Probability
