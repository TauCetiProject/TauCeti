/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.RingTheory.DedekindDomain.Countable
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Haar measures on the adelic points of an algebraic group

Let `G` be an affine algebraic group of finite type over a number field `K`. The group `G(𝔸_K)` is
the product of the archimedean points `∏_w G(K_w)` and the finite adelic points `G(𝔸_{K,f})`. This
file shows that a Haar measure on `G(𝔸_K)` is a product of Haar measures on the two factors.

## Main results

* `TauCeti.AdelicPoints.exists_measurePreserving_prod`: the factorization, with a prescribed Haar
  measure on the archimedean points.
-/

public section

open MeasureTheory NumberField
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

/-- **Every Haar measure on `G(𝔸_K)` is the product of Haar measures** on the archimedean and the
finite adelic points, the first of which can be prescribed. -/
theorem exists_measurePreserving_prod {K H : Type*} [Field K] [NumberField K] [CommRing H]
    [HopfAlgebra K H] [Algebra.FiniteType K H] [MeasurableSpace (AdelicPoints (𝓞 K) K H)]
    [BorelSpace (AdelicPoints (𝓞 K) K H)] [MeasurableSpace (∀ w, InfiniteLocalPoints K H w)]
    [BorelSpace (∀ w, InfiniteLocalPoints K H w)] [MeasurableSpace (FiniteAdelicPoints (𝓞 K) K H)]
    [BorelSpace (FiniteAdelicPoints (𝓞 K) K H)]
    (μ : Measure (∀ w, InfiniteLocalPoints K H w)) [μ.IsHaarMeasure]
    (ρ : Measure (AdelicPoints (𝓞 K) K H)) [ρ.IsHaarMeasure] :
    ∃ ν : Measure (FiniteAdelicPoints (𝓞 K) K H), ν.IsHaarMeasure ∧
      MeasurePreserving (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H) ρ (μ.prod ν) := by
  let e := infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H
  have : (ρ.map e).IsHaarMeasure := e.isHaarMeasure_map ρ
  obtain ⟨ν, hν, h⟩ := Measure.exists_isHaarMeasure_eq_prod μ (ρ.map e)
  exact ⟨ν, hν, e.continuous.measurable, h⟩

end TauCeti.AdelicPoints
