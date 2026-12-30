/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.CWType
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.AlgebraicTopology.Homotopy.CWType.Polyhedron
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.Homotopy.Homotopic.MappingSpace

/-!
# Mapping spaces out of a compact space have CW type

If `X` is compact and `Y` has the homotopy type of a CW complex, then so does the space `C(X, Y)` of
continuous maps with the compact-open topology (`ContinuousMap.cwType`, Milnor's theorem). No
separation axiom is needed on `X` or on `Y`.

The space `Y` is dominated by an open subset `U` of a real normed space `E`
(`TauCeti.CWType.exists_isOpen_homotopic_id`), so `C(X, Y)` is dominated by `C(X, U)`, which is an
open subset of the normed space `C(X, E)` and hence has CW type (`Topology.IsOpenEmbedding.cwType`).
A space dominated by a space of CW type has CW type (`ContinuousMap.Homotopic.cwType`).

## Main results

* `ContinuousMap.cwType`: mapping spaces from a compact space to a space of CW type have CW type.

## References

* J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. Amer. Math. Soc. 90
  (1959), 272–280, Theorem 3.
-/

public section

open ContinuousMap

universe u v

/-- **Milnor's theorem on mapping spaces.** If `X` is compact and `Y` has the homotopy type of a CW
complex, then so does the space of continuous maps `X → Y` with the compact-open topology. -/
instance ContinuousMap.cwType {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [TauCeti.CWType Y] : TauCeti.CWType C(X, Y) := by
  obtain ⟨E, _, _, U, hU, i, r, h⟩ := TauCeti.CWType.exists_isOpen_homotopic_id Y
  -- `C(X, Y)` is dominated by `C(X, U)`, an open subspace of the normed space `C(X, E)`.
  have := (isOpenEmbedding_postcomp (X := X) ⟨_, continuous_subtypeVal⟩
    hU.isOpenEmbedding_subtypeVal).cwType
  have hri : ((r.compLeftContinuousMap X).comp (i.compLeftContinuousMap X)).Homotopic
      (.id C(X, Y)) := by
    simpa only [compLeftContinuousMap_comp, compLeftContinuousMap_id] using
      h.compLeftContinuousMap X
  exact hri.cwType
