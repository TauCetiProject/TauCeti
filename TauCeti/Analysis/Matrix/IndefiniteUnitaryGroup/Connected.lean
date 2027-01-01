/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HomogeneousSpace
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Topology.Algebra.Group.Connected

/-!
# `PU(1, q)` is connected

The complex group `PU(1, q)` acts transitively on the open unit ball of `EuclideanSpace ℂ q`. The
stabilizer of the centre is isomorphic to `U(q)`, which is connected, and the ball is connected. So
`PU(1, q)` is connected.

## Main results

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.instConnectedSpace`: `PU(1, q)` is connected.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Metric

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- The complex group `PU(1, q)` is connected. -/
instance instConnectedSpace : ConnectedSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) := by
  have : ConnectedSpace (originStabilizer ℂ q) :=
    (unitaryGroupEquivOriginStabilizer ℂ q).surjective.connectedSpace
      (unitaryGroupEquivOriginStabilizer ℂ q).continuous
  have : ConnectedSpace (ball (0 : EuclideanSpace ℂ q) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_ball one_pos)
  have : ConnectedSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ ⧸ originStabilizer ℂ q) :=
    (quotientHomeomorphBall ℂ q).symm.surjective.connectedSpace
      (quotientHomeomorphBall ℂ q).symm.continuous
  exact (originStabilizer ℂ q).connectedSpace_of_quotient

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
