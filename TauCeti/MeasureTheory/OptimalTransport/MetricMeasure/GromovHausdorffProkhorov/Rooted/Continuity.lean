/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space

/-!
# Continuous maps to and from the rooted Gromov–Hausdorff–Prokhorov space

This file proves that two basic maps to and from the space `TauCeti.RootedGHPSpace` of classes of
rooted compact metric probability spaces are continuous:

* on a fixed compact carrier `X`, the class of `(X, x₀, μ)` as a function of the root `x₀` and the
  probability measure `μ`, for the topology of weak convergence;
* the map to `TauCeti.GHPSpace` that forgets the root of a class.

Neither is injective in general: the two ends of `[0, 1]` with Lebesgue measure give one rooted
class, and an end and the midpoint give two rooted classes with the same unrooted class.

## Main results

* `TauCeti.dist_toRootedGHPSpace_le_dist_add_levyProkhorovDist`: on one carrier, the distance of two
  rooted classes is at most the distance of the roots plus the Lévy–Prokhorov distance of the
  measures.
* `TauCeti.continuous_toRootedGHPSpace`: on one carrier, the rooted class depends continuously on
  the root and the measure.
* `TauCeti.RootedGHPSpace.lipschitzWith_forgetRoot`: forgetting the root is `1`-Lipschitz. So
  convergence of rooted classes implies convergence of the unrooted ones.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, (6), p. 4, for the rooted distance.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/RootedMeasuredGHSpace.lean`,
  `RootedMeasuredGHSpace.lipschitzWith_forgetRoot`, for the map that forgets the root.
-/

public section

open MeasureTheory

universe u

namespace TauCeti

section FixedCarrier

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On one compact carrier, the distance of the classes given by two roots and two probability
measures is at most the distance of the roots plus the Lévy–Prokhorov distance of the measures. -/
theorem dist_toRootedGHPSpace_le_dist_add_levyProkhorovDist (x₀ : X) (μ : ProbabilityMeasure X)
    (y₀ : X) (ν : ProbabilityMeasure X) :
    dist (toRootedGHPSpace X x₀ μ) (toRootedGHPSpace X y₀ ν) ≤
      dist x₀ y₀ + levyProkhorovDist (μ : Measure X) (ν : Measure X) :=
  (dist_toRootedGHPSpace x₀ μ y₀ ν).trans_le <|
    rootedGHPDist_le_dist_add_levyProkhorovDist (levyProkhorovEDist_ne_top _ _) x₀ y₀

/-- On one compact carrier, the class of a rooted compact metric probability space depends
continuously on its root and its probability measure, for the topology of weak convergence. -/
@[continuity, fun_prop]
theorem continuous_toRootedGHPSpace :
    Continuous fun z : X × ProbabilityMeasure X ↦ toRootedGHPSpace X z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z ↦ tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun w ↦ dist_toRootedGHPSpace_le_dist_add_levyProkhorovDist w.1 w.2 z.1 z.2) ?_
  have hc : Continuous fun w : X × ProbabilityMeasure X ↦
      dist w.1 z.1 + dist (LevyProkhorov.ofMeasure w.2) (LevyProkhorov.ofMeasure z.2) := by
    have := LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := X)
    fun_prop
  simpa [LevyProkhorov.dist_probabilityMeasure_def] using hc.tendsto z

end FixedCarrier

namespace RootedGHPSpace

/-- Forgetting the root of a class does not increase distances. -/
theorem lipschitzWith_forgetRoot : LipschitzWith 1 forgetRoot :=
  .mk_one fun p q ↦ by
    rw [forgetRoot_def, forgetRoot_def, ProbabilityMeasure.dist_toGHPSpace, dist_def]
    exact ghpDist_le_rootedGHPDist (rootedGHPEDist_ne_top (by simp) _ _)

/-- Convergence of rooted classes implies convergence of the unrooted ones. -/
@[continuity, fun_prop]
theorem continuous_forgetRoot : Continuous forgetRoot :=
  lipschitzWith_forgetRoot.continuous

end RootedGHPSpace

end TauCeti
