/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
import TauCeti.Algebra.Ring.Invertible

/-!
# The transform `T ↦ T (1 + ω T)⁻¹` in an algebra

Let `ω` be a scalar and let `T` be an element of an algebra for which `1 + ω T` is invertible. The
transform `T' = T (1 + ω T)⁻¹` satisfies `1 - ω T' = (1 + ω T)⁻¹`. So `1 - ω T'` is invertible, and
the transform with the scalar `-ω` recovers `T = T' (1 - ω T')⁻¹`. If `T` is the inverse of an
operator `A`, then `T'` is the inverse of `A + ω`, and this says that a shift by `ω` is undone by a
shift by `-ω`.

## Main results

* `IsUnit.one_add_neg_smul_mul_ringInverse`: `1 - ω T' = (1 + ω T)⁻¹`.
* `TauCeti.isUnit_one_add_neg_smul_mul_ringInverse`: `1 - ω T'` is invertible.
* `IsUnit.mul_ringInverse_mul_ringInverse_one_add_neg_smul`: `T' (1 - ω T')⁻¹ = T`.
-/

public section

open scoped Ring

namespace IsUnit

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {ω : R} {T : A}

/-- If `1 + ω T` is invertible and `T' = T (1 + ω T)⁻¹`, then `1 - ω T' = (1 + ω T)⁻¹`. This
is the resolvent identity `Ring.inverse_one_sub_eq` for `-ω T`. -/
theorem one_add_neg_smul_mul_ringInverse (h : IsUnit (1 + ω • T)) :
    1 + (-ω) • (T * (1 + ω • T)⁻¹ʳ) = (1 + ω • T)⁻¹ʳ := by
  have := Ring.inverse_one_sub_eq (x := (-ω) • T) (by simpa using h)
  simpa using this.symm

/-- **The transform with `-ω` undoes the transform with `ω`**: if `1 + ω T` is invertible and
`T' = T (1 + ω T)⁻¹`, then `T' (1 - ω T')⁻¹ = T`. -/
theorem mul_ringInverse_mul_ringInverse_one_add_neg_smul (h : IsUnit (1 + ω • T)) :
    T * (1 + ω • T)⁻¹ʳ * (1 + (-ω) • (T * (1 + ω • T)⁻¹ʳ))⁻¹ʳ = T := by
  rw [h.one_add_neg_smul_mul_ringInverse, mul_assoc, Ring.mul_inverse_cancel _ h.ringInverse,
    mul_one]

end IsUnit

namespace TauCeti

/-- For `T' = T (1 + ω T)⁻¹` the element `1 - ω T'` is invertible. If `1 + ω T` is not invertible,
then its inverse is `0` by convention, and `1 - ω T' = 1`. -/
theorem isUnit_one_add_neg_smul_mul_ringInverse {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : R) (T : A) : IsUnit (1 + (-ω) • (T * (1 + ω • T)⁻¹ʳ)) := by
  by_cases h : IsUnit (1 + ω • T)
  · rw [h.one_add_neg_smul_mul_ringInverse]
    exact h.ringInverse
  · simp [Ring.inverse_non_unit _ h]

end TauCeti
