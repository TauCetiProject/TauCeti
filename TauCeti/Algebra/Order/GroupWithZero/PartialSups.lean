/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Order.PartialSups
import Mathlib.Algebra.Order.GroupWithZero.Finset

/-!
# Partial suprema in ordered groups with zero

Multiplication by a nonnegative constant commutes with `partialSups`. This is the analogue, for
groups with zero, of Mathlib's `partialSups_const_mul` for ordered groups. It applies to the running
maxima of a rescaled real sequence.
-/

public section

namespace TauCeti

variable {ι G₀ : Type*} [GroupWithZero G₀] [SemilatticeSup G₀] [Preorder ι]
  [LocallyFiniteOrderBot ι]

/-- The partial suprema of `c * f` are `c` times those of `f`, for `0 ≤ c`. -/
theorem partialSups_const_mul₀ [PosMulReflectLT G₀] {c : G₀} (hc : 0 ≤ c) (f : ι → G₀) (i : ι) :
    partialSups (c * f ·) i = c * partialSups f i := by
  rw [partialSups_apply, partialSups_apply, Finset.mul₀_sup' hc]

end TauCeti
