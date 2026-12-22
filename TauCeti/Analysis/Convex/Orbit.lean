/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The convex hull of an orbit

A group acting on a module by linear maps permutes each orbit, and linear maps commute with convex
hulls, so the convex hull of an orbit is stable under the group
(`MulAction.smul_convexHull_orbit`). For the Weyl group acting on weights, this is the symmetry of
the polytope spanned by a Weyl orbit.
-/

public section

open Pointwise

namespace MulAction

variable {𝕜 E G : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Group G]
  [DistribMulAction G E] [SMulCommClass G 𝕜 E]

/-- **The convex hull of an orbit is stable under the group**, when the group acts on the module by
linear maps. -/
@[simp]
theorem smul_convexHull_orbit (g : G) (x : E) :
    g • convexHull 𝕜 (orbit G x) = convexHull 𝕜 (orbit G x) := by
  have h := (DistribSMul.toLinearMap 𝕜 E g).image_convexHull (orbit G x)
  have hfun : ⇑(DistribSMul.toLinearMap 𝕜 E g) = (g • ·) :=
    funext (DistribSMul.toLinearMap_apply 𝕜 E g)
  simpa only [hfun, Set.image_smul, smul_orbit] using h

end MulAction
