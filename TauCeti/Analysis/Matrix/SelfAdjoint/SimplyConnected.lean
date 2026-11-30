/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The Hermitian matrices are simply connected

The Hermitian matrices `selfAdjoint (Matrix m m 𝕜)` form a finite-dimensional real vector space,
so they are simply connected and locally path connected. Since `Matrix m m 𝕜` carries no global
norm, the instances are proved with the `ℓ²` operator norm `Matrix.l2OpNormedAlgebraReal`, whose
topology is the usual one. They let covering-space lifting criteria, such as
`IsCoveringMap.existsUnique_continuousMap_lifts`, apply to maps out of the Hermitian matrices.

## Main results

* `TauCeti.instSimplyConnectedSpaceSelfAdjointMatrix`: the Hermitian matrices are simply connected.
* `TauCeti.instLocallyPathConnectedSpaceSelfAdjointMatrix`: they are locally path connected.
-/

public section

namespace TauCeti

variable {m 𝕜 : Type*} [Finite m] [RCLike 𝕜]

open scoped Matrix.Norms.L2Operator in
/-- The Hermitian matrices are simply connected, as a real vector space. -/
instance instSimplyConnectedSpaceSelfAdjointMatrix :
    SimplyConnectedSpace (selfAdjoint (Matrix m m 𝕜)) := by
  cases nonempty_fintype m
  classical
  let := Matrix.l2OpNormedAlgebraReal (n := m) (𝕜 := 𝕜)
  infer_instance

open scoped Matrix.Norms.L2Operator in
/-- The Hermitian matrices are locally path connected, as a real vector space. -/
instance instLocallyPathConnectedSpaceSelfAdjointMatrix :
    LocallyPathConnectedSpace (selfAdjoint (Matrix m m 𝕜)) := by
  cases nonempty_fintype m
  classical
  let := Matrix.l2OpNormedAlgebraReal (n := m) (𝕜 := 𝕜)
  infer_instance

end TauCeti
