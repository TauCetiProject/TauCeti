/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Norms of list sums with termwise bounds

If every term `f i` of a list sum is bounded by `c i * w`, then the norm of the sum is bounded by
`(∑ c i) * w` (`TauCeti.norm_list_sum_map_le`). Unlike the bound by the sum of the norms, this keeps
a common factor `w`, such as a weight in a frequency variable, outside the sum. Lists rather than
finite sets are used because the index list may contain repetitions, as the lists of sublists in
the Leibniz rule for iterated derivatives do.
-/

public section

namespace TauCeti

/-- **A termwise bound for a list sum.** If `‖f i‖ ≤ c i * w` for every entry `i` of `l`, then
`‖∑ f i‖ ≤ (∑ c i) * w`, the sums running over `l` with repetitions. -/
theorem norm_list_sum_map_le {ι F : Type*} [SeminormedAddCommGroup F] {l : List ι}
    {f : ι → F} {c : ι → ℝ} {w : ℝ} (h : ∀ i ∈ l, ‖f i‖ ≤ c i * w) :
    ‖(l.map f).sum‖ ≤ (l.map c).sum * w := by
  refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
  rw [List.map_map, ← List.sum_map_mul_right]
  exact List.sum_le_sum h

end TauCeti
