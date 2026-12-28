/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.Topology.MetricSpace.Coarse.LocallyFinite

/-!
# Uniform local finiteness of word metrics

The word metric of a finite generating family is uniformly locally finite because its closed
balls at the identity are finite and left multiplication preserves distances.
-/

public section

namespace Group.Generators

/-- A word metric from a finite generating family is uniformly locally finite. -/
@[to_additive /-- An additive word metric from a finite family is uniformly locally finite. -/]
theorem isUniformlyLocallyFinite {G ι : Type*} [Group G] [Finite ι]
    (P : Group.Generators G ι) : Metric.IsUniformlyLocallyFinite P.WithWordMetric :=
  Metric.isUniformlyLocallyFinite_iff_finite_closedBall_one.mpr (P.finite_closedBall 1)

end Group.Generators
