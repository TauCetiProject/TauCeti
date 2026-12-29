/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.PointProcess

import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Existence of Poisson point processes

On a Lindelöf space with a countably generated σ-algebra, every locally finite intensity `Λ` is
the intensity of a Poisson point process: there is a probability measure on the point measures
`PointMeasure S` under which the identity is a Poisson point process with intensity `Λ`. Atoms of
`Λ` are allowed, so the realizations may have multiple points. With the Borel σ-algebra, this
covers every locally finite measure on a Polish space, and every measure finite on compact sets on
a locally compact Polish space.

The law is obtained from the sampling law `Measure.poissonLaw Λ` on all measures: its realizations
are almost surely integer-valued and locally finite, so it is carried by the point measures, and a
measurable version of the identity with values in `PointMeasure S` transports it there.

## Main results

* `MeasureTheory.Measure.exists_isPoissonPointProcess`: a locally finite intensity on a Lindelöf
  space with a countably generated σ-algebra has a Poisson law on the point measures.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.6, p. 21.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 3.2.1,
  p. 60 (atomless intensities).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace MeasureTheory.Measure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- **Existence of Poisson point processes**: on a Lindelöf space with a countably generated
σ-algebra, every locally finite measure `Λ` is the intensity of a Poisson point process, realized
by the identity under a probability measure on the point measures. -/
theorem exists_isPoissonPointProcess [LindelofSpace S] [MeasurableSpace.CountablyGenerated S]
    (Λ : Measure S) [IsLocallyFiniteMeasure Λ] :
    ∃ Q : Measure (PointMeasure S), IsProbabilityMeasure Q ∧ IsPoissonPointProcess Q id Λ := by
  have := Λ.finiteSpanningSetsInOpen.sigmaFinite
  have hΛ := Measure.isPoissonRandomMeasure_poissonLaw Λ
  obtain ⟨L, hL, hLid⟩ := PointMeasure.exists_measurable_ae_eq aemeasurable_id
    hΛ.ae_isIntegerValued (hΛ.ae_isLocallyFiniteMeasure.mono fun _ _ ↦ inferInstance)
  have hQ : IsPoissonPointProcess (Λ.poissonLaw.map L) id Λ := by
    refine hΛ.of_identDistrib PointMeasure.measurable_toMeasure
      ⟨aemeasurable_id, PointMeasure.measurable_toMeasure.aemeasurable, ?_⟩
    -- `id ξ` and `ξ` agree definitionally; `map_map` is stated with the composite as written.
    rw [Measure.map_map (g := fun ξ : PointMeasure S ↦ ((id ξ : PointMeasure S) : Measure S))
      PointMeasure.measurable_toMeasure hL]
    exact Measure.map_congr (hLid.mono fun _ h ↦ h.symm)
  exact ⟨_, hQ.isProbabilityMeasure, hQ⟩

end MeasureTheory.Measure
