/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.Analysis.Fourier.Multiplier.ProjectionFamily

/-!
# Sharp interval decompositions on the line

A Hilbert transform bound gives a projection family for bounded intervals that are
pairwise disjoint up to null sets. Changes on null sets, such as including endpoints,
do not affect the projections. If finitely many intervals cover each compact set away
from zero almost everywhere, finite sums of ranges are dense at finite exponents above one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.3.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- Almost disjoint sets that agree almost everywhere with bounded intervals and admit
finite covers off zero yield a dense projection decomposition when the Hilbert transform
is bounded. -/
theorem FourierMultiplierBound.exists_intervalProjectionFamily
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (ht : p ≠ ∞) {S : ι → Set ℝ} (hi : ∀ i, ∃ a b, S i =ᵐ[volume] Ioo a b)
    (hd : Pairwise (AEDisjoint volume on S))
    (hc : ∀ K : Set ℝ, IsCompact K → 0 ∉ K →
      ∃ s : Finset ι, ∀ᵐ ξ, ξ ∈ K → ξ ∈ ⋃ i ∈ s, S i) :
    ∃ D : ProjectionFamily ι ℂ (Lp X p (volume : Measure ℝ)),
      (∀ i, ‖D.component i‖ ≤ C) ∧ Dense D.finiteSumsOfRanges ∧
      ∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
        (D.component i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a) := by
  choose l u hu using hi
  refine exists_projectionFamily_of_fourierMultiplierBound_indicator
    (C := fun _ ↦ C) hp ht (fun i ↦ measurableSet_Ioo.nullMeasurableSet.congr (hu i).symm)
    hd hc ?_
  intro i
  refine FourierMultiplierBound.congr ?_ (indicator_ae_eq_of_ae_eq_set (hu i).symm)
  rw [← comp_intervalProjectionSymbol_eq_indicator]
  simpa only [ContinuousLinearMap.id_comp] using h.intervalProjection_of_hilbert hp.le (l i) (u i)

end TauCeti
