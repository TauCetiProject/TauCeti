/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.Topology.Covering.FiniteGeneration

/-!
# Finite generation of the fundamental group of a compact space

The fundamental group of a compact connected manifold, and more generally of every compact
Hausdorff space with a universal cover, is finitely generated
(`TauCeti.UniversalCover.fg_fundamentalGroup_of_compactSpace`). It acts on the universal cover by a
covering action whose quotient is the given space, so this is a case of
`IsQuotientCoveringMap.groupFG_of_compactSpace`.
-/

public section

namespace TauCeti.UniversalCover

/-- **The fundamental group of a compact Hausdorff space is finitely generated**, if the space is
path-connected, locally path-connected and semilocally simply connected, such as a compact connected
manifold. -/
theorem fg_fundamentalGroup_of_compactSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) : Group.FG (FundamentalGroup X x₀) :=
  (isQuotientCoveringMap (x₀ := x₀)).groupFG_of_compactSpace

end TauCeti.UniversalCover
