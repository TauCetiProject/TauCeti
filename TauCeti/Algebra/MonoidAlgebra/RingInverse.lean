/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The inverse of a group element in the group algebra

The basis element `single g 1` of a group algebra is a unit with inverse `single g⁻¹ 1`. This file
states this for `Ring.inverse` (`MonoidAlgebra.ringInverse_single_one`).
-/

public section

namespace MonoidAlgebra

/-- The inverse of the basis element at `g` in a group algebra is the basis element at `g⁻¹`. -/
@[to_additive (dont_translate := R) (attr := simp)
/-- The inverse of the basis element at `a` in the algebra of an additive group is the basis element
at `-a`. -/]
theorem ringInverse_single_one {R G : Type*} [Semiring R] [Group G] (g : G) :
    Ring.inverse (single g (1 : R)) = single g⁻¹ 1 := by
  have h (x : G) : single x (1 : R) * single x⁻¹ 1 = 1 := by
    rw [single_mul_single, mul_inv_cancel, one_mul, one_def]
  exact Ring.inverse_unit ⟨single g 1, single g⁻¹ 1, h g, by simpa using h g⁻¹⟩

end MonoidAlgebra
