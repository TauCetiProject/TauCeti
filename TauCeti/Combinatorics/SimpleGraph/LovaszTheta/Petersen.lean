/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Regular
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Petersen

/-!
# The Lovász theta function of the Petersen graph

The Petersen graph `KG(5, 2)` (`TauCeti.petersenGraph`) has `ϑ = 4`. It is `3`-regular on `10`
vertices with smallest adjacency eigenvalue `-2` (`TauCeti.smallestEigenvalue_petersenGraph`), so
the ratio bound `SimpleGraph.lovaszTheta_mul_le` reads `5 ϑ ≤ 20`; and the star of the `2`-subsets
through a fixed point is an independent set of size `4`, so `4 = α ≤ ϑ`. In particular the
ratio bound is attained, and `ϑ` equals the independence number.

## Main results

* `TauCeti.lovaszTheta_petersenGraph`: `ϑ(KG(5, 2)) = 4`.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §24, Lemma 24 and
  (24.2), pp. 27–28.
-/

public section

open SimpleGraph

namespace TauCeti

/-- **The Lovász theta function of the Petersen graph is `4`**, its independence number: the
ratio bound `ϑ (3 - λₙ) ≤ 10 (-λₙ)` with `λₙ = -2` gives `ϑ ≤ 4`, and `α = 4 ≤ ϑ`. -/
theorem lovaszTheta_petersenGraph : petersenGraph.lovaszTheta = 4 := by
  refine le_antisymm ?_ ?_
  · have h := lovaszTheta_mul_le petersenGraph_card.2.1
    rw [smallestEigenvalue_petersenGraph, petersenGraph_card.1] at h
    norm_num at h
    linarith
  · simpa [indepNum_petersenGraph] using petersenGraph.indepNum_le_lovaszTheta

end TauCeti
