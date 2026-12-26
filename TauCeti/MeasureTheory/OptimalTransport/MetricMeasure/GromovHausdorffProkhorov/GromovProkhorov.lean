/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds

/-!
# Gromov–Prokhorov convergence from Gromov–Hausdorff–Prokhorov convergence

The Gromov–Prokhorov distance compares only the measures of two spaces, not their carriers. On the
Gromov–Hausdorff–Prokhorov space `TauCeti.GHPSpace` it is at most the distance of the classes
(`TauCeti.GHPSpace.gromovProkhorovEDist_measure_le_edist`). So if the classes of compact metric
probability spaces converge in `TauCeti.GHPSpace`, their measures converge for the Gromov–Prokhorov
distance (`TauCeti.tendsto_gromovProkhorovEDist_of_tendsto_toGHPSpace`).

The converse fails, even for measures of full support: a vanishing proportion of the mass can keep
the carrier from shrinking.

## References

* A. Greven, P. Pfaffelhuber and A. Winter, *Convergence in distribution of random metric measure
  spaces (Λ-coalescent measure trees)*, Probab. Theory Related Fields 145 (2009), 285–322,
  Definition 5.1, for the Gromov–Prokhorov distance.
* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, (6), p. 4, for the Gromov–Hausdorff–Prokhorov distance.
-/

public section

open MeasureTheory Filter
open scoped Topology

universe u v

namespace TauCeti

/-- The Gromov–Prokhorov distance between the measures of two classes is at most the distance of the
classes. -/
theorem GHPSpace.gromovProkhorovEDist_measure_le_edist (p q : GHPSpace) :
    gromovProkhorovEDist (p.measure : Measure p.Rep) (q.measure : Measure q.Rep) ≤ edist p q :=
  (gromovProkhorovEDist_le_ghpEDist _ _).trans_eq (p.edist_def q).symm

/-- If the classes of compact metric probability spaces converge in the Gromov–Hausdorff–Prokhorov
space, the measures converge for the Gromov–Prokhorov distance. -/
theorem tendsto_gromovProkhorovEDist_of_tendsto_toGHPSpace {ι : Type*} {l : Filter ι}
    {X : ι → Type u} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {Y : Type v} [MetricSpace Y]
    [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ∀ i, ProbabilityMeasure (X i)} {ν : ProbabilityMeasure Y}
    (h : Tendsto (fun i ↦ toGHPSpace (X i) (μ i)) l (𝓝 (toGHPSpace Y ν))) :
    Tendsto (fun i ↦ gromovProkhorovEDist (μ i : Measure (X i)) (ν : Measure Y)) l (𝓝 0) := by
  have h' := tendsto_iff_edist_tendsto_0.1 h
  simp only [ProbabilityMeasure.edist_toGHPSpace] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ ↦ zero_le)
    fun _ ↦ gromovProkhorovEDist_le_ghpEDist _ _

end TauCeti
