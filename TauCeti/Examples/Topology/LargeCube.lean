/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Constructions.SmallSupport

/-!
# Small support in the large binary cube

In the product `Type → ZMod 2`, the points with `Small.{0}` support form a dense,
nonclosed subset. Its inverse image under every continuous map from a space in
`Type` is closed.

## Main results

* `TauCeti.compHaus_large_cube_dense` gives density.
* `TauCeti.compHaus_large_cube_not_closed` gives nonclosedness.
* `Continuous.compHaus_large_cube_small_preimage` gives closed inverse images.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Examples 11.12 and 11.16, for the
  compact Hausdorff context.
-/

public section

open Set Function

namespace TauCeti

/-- The points of the large binary cube with small support are dense. -/
theorem compHaus_large_cube_dense :
    Dense {t : Type → ZMod 2 | Small.{0} t.support} :=
  dense_setOf_small_support

/-- The points of the large binary cube with small support do not form a closed set. -/
theorem compHaus_large_cube_not_closed :
    ¬IsClosed {t : Type → ZMod 2 | Small.{0} t.support} :=
  not_isClosed_setOf_small_support not_small_type

end TauCeti

/-- A continuous map from a space in `Type` to the large binary cube has closed
inverse image of the small-support subset. -/
theorem Continuous.compHaus_large_cube_small_preimage {S : Type} [TopologicalSpace S]
    {h : S → Type → ZMod 2} (hh : Continuous h) :
    IsClosed (h ⁻¹' {t | Small.{0} t.support}) :=
  hh.isClosed_preimage_setOf_small_support
