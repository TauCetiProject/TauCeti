/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs

/-!
# Absolute-value bounds for lattice operations
-/

public section

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- An absolute-value bound is equivalent to two bounds on the vector. -/
theorem abs_le_iff_neg_le_and_le {v w : E} : |v| ≤ w ↔ -w ≤ v ∧ v ≤ w := by
  rw [abs_le', and_comm, neg_le]

/-- The absolute value of a supremum is bounded by the sum of the absolute values. -/
theorem abs_sup_le_add (a b : E) : |a ⊔ b| ≤ |a| + |b| := by
  refine abs_le'.2 ⟨sup_le ?_ ?_, ?_⟩
  · exact (le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b))
  · exact (le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a))
  · rw [neg_sup]
    exact inf_le_left.trans ((neg_le_abs a).trans (le_add_of_nonneg_right (abs_nonneg b)))

/-- The absolute value of an infimum is bounded by the sum of the absolute values. -/
theorem abs_inf_le_add (a b : E) : |a ⊓ b| ≤ |a| + |b| := by
  have h := abs_sup_le_add (-a) (-b)
  rwa [← neg_inf, abs_neg, abs_neg, abs_neg] at h

end TauCeti
