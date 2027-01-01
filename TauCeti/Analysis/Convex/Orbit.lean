/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.GroupTheory.GroupAction.Basic
import TauCeti.Analysis.Convex.Extreme

/-!
# The convex hull of an orbit

A group acting on a module by linear maps permutes each orbit, and linear maps commute with convex
hulls, so the convex hull of an orbit is stable under the group
(`MulAction.smul_convexHull_orbit`). For the Weyl group acting on weights, this is the symmetry of
the polytope spanned by a Weyl orbit. It scales with the point
(`MulAction.convexHull_orbit_smul`).

Over a linearly ordered field, the extreme points of the convex hull of a finite orbit are exactly
the points of the orbit (`MulAction.extremePoints_convexHull_orbit`): the hull has some extreme
point, and the group permutes the orbit transitively. So a finite orbit is determined by its convex
hull.
-/

public section

open Pointwise

namespace MulAction

section Semiring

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

end Semiring

section CommSemiring

variable {𝕜 E G : Type*} [CommSemiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [Monoid G] [MulAction G E] [SMulCommClass G 𝕜 E]

variable (G) in
/-- **The convex hull of the orbit of a multiple** `c • x` is the multiple by `c` of the convex hull
of the orbit of `x`, when the action commutes with scalars. -/
theorem convexHull_orbit_smul (c : 𝕜) (x : E) :
    convexHull 𝕜 (orbit G (c • x)) = c • convexHull 𝕜 (orbit G x) := by
  rw [← convexHull_smul, orbit, orbit, Set.smul_set_range]
  simp only [smul_comm _ c x]

end CommSemiring

section LinearOrderedField

variable {𝕜 E G : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Group G] [DistribMulAction G E] [SMulCommClass G 𝕜 E]

/-- **The extreme points of the convex hull of a finite orbit are the points of the orbit**, when
the group acts on the module by linear maps. -/
theorem extremePoints_convexHull_orbit {x : E} (hx : (orbit G x).Finite) :
    (convexHull 𝕜 (orbit G x)).extremePoints 𝕜 = orbit G x := by
  refine extremePoints_convexHull_subset.antisymm ?_
  obtain ⟨y, hy⟩ := hx.extremePoints_convexHull_nonempty (𝕜 := 𝕜) (nonempty_orbit x)
  have hyx := orbit_eq_iff.mpr (extremePoints_convexHull_subset hy)
  rw [← hyx] at hy ⊢
  rintro _ ⟨g, rfl⟩
  -- Translation by `g` is a linear automorphism preserving the convex hull of the orbit.
  have h := (DistribSMul.toLinearMap 𝕜 E g).image_extremePoints (MulAction.injective g)
    (convexHull 𝕜 (orbit G y))
  have hfun : ⇑(DistribSMul.toLinearMap 𝕜 E g) = (g • ·) :=
    funext (DistribSMul.toLinearMap_apply 𝕜 E g)
  rw [hfun, Set.image_smul, Set.image_smul, smul_convexHull_orbit] at h
  exact h ▸ Set.smul_mem_smul_set hy

end LinearOrderedField

end MulAction
