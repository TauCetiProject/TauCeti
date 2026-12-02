/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Circle

/-!
# Finite products on the unit circle

The coercion `Circle → ℂ` is the monoid homomorphism `Circle.coeHom`, so it commutes with finite
products (`Circle.coe_prod`), next to Mathlib's `Circle.coe_mul`.
-/

public section

namespace Circle

/-- The coercion to `ℂ` of a finite product of points of the circle is the product of their
coercions. -/
@[simp, norm_cast]
theorem coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod coeHom f s

end Circle
