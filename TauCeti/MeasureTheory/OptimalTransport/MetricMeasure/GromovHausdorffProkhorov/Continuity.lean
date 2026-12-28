/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds

/-!
# Continuous maps to and from the Gromov–Hausdorff–Prokhorov space

This file proves that two basic maps to and from the space `TauCeti.GHPSpace` of classes of compact
metric probability spaces are continuous, hence measurable for the Borel σ-algebras:

* on a fixed compact carrier `X`, the class of `(X, μ)` as a function of the probability measure
  `μ`, for the topology of weak convergence;
* the map to Mathlib's Gromov–Hausdorff space that forgets the measure of a class.

Neither map increases distances, when the probability measures on `X` have the Lévy–Prokhorov
distance. Neither is injective in general: the Dirac masses at the two ends of `[0, 1]` give one
class, and those at `0` and `1/2` give two classes with the same carrier.

## Main results

* `MeasureTheory.ProbabilityMeasure.dist_toGHPSpace_le_levyProkhorovDist`: on one carrier, the
  distance of two classes is at most the Lévy–Prokhorov distance of the measures.
* `TauCeti.lipschitzWith_toGHPSpace`, `TauCeti.continuous_toGHPSpace`: on one carrier,
  the class is a `1`-Lipschitz function of the measure for the Lévy–Prokhorov distance, and depends
  continuously on it for weak convergence.
* `Continuous.toGHPSpace_map`: for a continuous map `f` to a compact space `X`, the class of
  `(X, m.map f)` depends continuously on `m`.
* `TauCeti.GHPSpace.lipschitzWith_toGHSpace`: forgetting the measure is `1`-Lipschitz. So
  convergence of classes implies Gromov–Hausdorff convergence of the carriers.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, (15), p. 10, for the comparison with the Gromov–Hausdorff distance.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/GHPUnderlyingProjection.lean`,
  `MeasuredGHSpace.lipschitzWith_underlyingGH`, for the map that forgets the measure.
-/

public section

open MeasureTheory

universe u v

namespace TauCeti

section FixedCarrier

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X]

/-- On one compact carrier, the distance of the classes given by two probability measures is at
most the Lévy–Prokhorov distance of the measures. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.dist_toGHPSpace_le_levyProkhorovDist
    (μ ν : ProbabilityMeasure X) :
    dist (toGHPSpace X μ) (toGHPSpace X ν) ≤ levyProkhorovDist (μ : Measure X) (ν : Measure X) :=
  (μ.dist_toGHPSpace ν).trans_le (ghpDist_le_levyProkhorovDist (levyProkhorovEDist_ne_top _ _))

/-- On one compact carrier, the class is a `1`-Lipschitz function of the probability measure, for
the Lévy–Prokhorov distance. -/
theorem lipschitzWith_toGHPSpace :
    LipschitzWith 1 fun μ : LevyProkhorov (ProbabilityMeasure X) ↦ toGHPSpace X μ.toMeasure :=
  .mk_one fun μ ν ↦ by
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    exact μ.toMeasure.dist_toGHPSpace_le_levyProkhorovDist ν.toMeasure

/-- On one compact carrier, the class of a compact metric probability space depends continuously
on its probability measure, for the topology of weak convergence. -/
@[continuity, fun_prop]
theorem continuous_toGHPSpace : Continuous (toGHPSpace X) :=
  lipschitzWith_toGHPSpace.continuous.comp LevyProkhorov.continuous_ofMeasure_probabilityMeasure

/-- For a continuous map `f` to a compact metric space `X`, the class of `X` with the image of a
probability measure `m` under `f` depends continuously on `m`. The carrier is the whole of `X`,
even when `f` is not onto. -/
@[fun_prop]
theorem _root_.Continuous.toGHPSpace_map {S : Type v} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {f : S → X} (hf : Continuous f) :
    Continuous fun m : ProbabilityMeasure S ↦ toGHPSpace X (m.map f) :=
  continuous_toGHPSpace.comp (ProbabilityMeasure.continuous_map hf)

end FixedCarrier

namespace GHPSpace

/-- Forgetting the measure of a class does not increase distances: the Gromov–Hausdorff distance
of the carriers is at most the distance of the classes. -/
theorem lipschitzWith_toGHSpace : LipschitzWith 1 toGHSpace :=
  .mk_one fun p q ↦ by
    simpa only [toGHSpace_def, dist_def, GromovHausdorff.ghDist] using
      ghDist_le_ghpDist (p.measure : Measure p.Rep) (q.measure : Measure q.Rep)

/-- Convergence of classes implies Gromov–Hausdorff convergence of the carriers. -/
@[continuity, fun_prop]
theorem continuous_toGHSpace : Continuous toGHSpace :=
  lipschitzWith_toGHSpace.continuous

end GHPSpace

end TauCeti
