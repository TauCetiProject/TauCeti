/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Geometric sums of endomorphisms

`Module.End.range_pow_sub_one_eq_map_range_geom_sum` expresses the range of a power
minus the identity as the image of the geometric sum's range. When that sum is a unit,
`Module.End.range_pow_sub_one_of_isUnit_geom_sum` identifies this range with the range
of the original endomorphism minus the identity.
-/

public section

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- For an endomorphism `f` of a module with additive inverses over a semiring, the image
of `f ^ n - 1` is the image of the length-`n` geometric sum of `f` under `f - 1`. -/
theorem range_pow_sub_one_eq_map_range_geom_sum (f : End R M) (n : ℕ) :
    LinearMap.range (f ^ n - 1) =
      (LinearMap.range (∑ i ∈ Finset.range n, f ^ i)).map (f - 1) := by
  rw [← mul_geom_sum, mul_eq_comp, LinearMap.range_comp]

/-- If the length-`n` geometric sum of an endomorphism `u` of a module with additive
inverses over a semiring is a unit, then `u ^ n - 1` and `u - 1` have the same range. -/
theorem range_pow_sub_one_of_isUnit_geom_sum (u : End R M) {n : ℕ}
    (h : IsUnit (∑ i ∈ Finset.range n, u ^ i)) :
    LinearMap.range (u ^ n - 1) = LinearMap.range (u - 1) := by
  have hsurj := ((Module.End.isUnit_iff _).1 h).surjective
  rw [u.range_pow_sub_one_eq_map_range_geom_sum n,
    LinearMap.range_eq_top.2 hsurj, Submodule.map_top]

end Module.End
