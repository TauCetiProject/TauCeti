/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber

/-!
# Points of the fibres of a morphism of schemes

Let `f : X ⟶ Y` be a morphism of schemes and `y` a point of `Y`. The embedding of the
scheme-theoretic fibre `f⁻¹(y) ⟶ X` sends every point of the fibre to a point over `y`
(`AlgebraicGeometry.Scheme.Hom.apply_fiberι`). This is the pointwise form of Mathlib's
`AlgebraicGeometry.Scheme.Hom.range_fiberι`.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The embedding of the fibre over `y` sends its points to points over `y`. -/
@[simp]
lemma apply_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y) : f (f.fiberι y z) = y := by
  rw [← Set.mem_singleton_iff, ← Set.mem_preimage, ← f.range_fiberι]
  exact Set.mem_range_self z

end AlgebraicGeometry.Scheme.Hom
