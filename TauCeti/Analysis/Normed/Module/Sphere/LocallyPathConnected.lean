/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import TauCeti.Topology.Connected.LocallyPathConnected

/-!
# Spheres in normed spaces are locally path-connected

A sphere of positive radius in a real normed space is a quotient of the complement of its centre,
by radial projection. The complement is open in a locally convex space, so it is locally
path-connected, and so is the sphere (`TauCeti.locallyPathConnectedSpace_sphere`). A sphere of
radius `0` is a point and one of negative radius is empty. No dimension or inner product is assumed;
for Euclidean spheres this also follows from their manifold structure.

## Main results

* `TauCeti.locallyPathConnectedSpace_sphere`: spheres are locally path-connected.
-/

public section

open Metric Topology

namespace TauCeti

/-- **Spheres in a real normed space are locally path-connected.** -/
theorem locallyPathConnectedSpace_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (r : ℝ) : LocallyPathConnectedSpace (sphere c r) := by
  rcases le_or_gt r 0 with hr | hr
  · have : Subsingleton (sphere c r) := (subsingleton_sphere c hr).coe_sort
    infer_instance
  have : LocallyPathConnectedSpace ({0}ᶜ : Set E) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  -- The sphere about `0` is a factor of the open complement of `0`, in polar coordinates.
  have : LocallyPathConnectedSpace (sphere (0 : E) r) :=
    (isQuotientMap_fst.comp (homeomorphSphereProd E r hr).isQuotientMap).locallyPathConnectedSpace
  exact ((Homeomorph.addLeft c).subtype (p := (· ∈ sphere 0 r)) (q := (· ∈ sphere c r))
    (by simp)).locallyPathConnectedSpace

end TauCeti
