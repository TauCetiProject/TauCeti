/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Extended-real powers of the finite `PiLp` norm

For `0 < p < ∞`, the `p`-th power of the finite `PiLp` norm, read in `ℝ≥0∞`, is the sum of the
`p`-th powers of the extended norms of the coordinates (`PiLp.ofReal_norm_rpow_eq_sum`). This is
the extended-real form of `PiLp.norm_rpow_eq_sum`. It is stated through `ENNReal.ofReal` of the
real norm, so no `Fact (1 ≤ p)` instance is needed.

The lemma lives in this sibling of `TauCeti.Analysis.Normed.Lp.PiLp.Basic` rather than in that
file, which has more than 16,000 transitive importers in Tau Ceti.
-/

public section

open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {E : ι → Type*} [∀ i, SeminormedAddGroup (E i)]

/-- For `0 < p < ∞`, the `p`-th power of the finite `PiLp` norm, as an extended real, is the sum
of the `p`-th powers of the extended norms of the coordinates. -/
theorem ofReal_norm_rpow_eq_sum (hp : 0 < p.toReal) (x : PiLp p E) :
    ENNReal.ofReal ‖x‖ ^ p.toReal = ∑ i, ‖x i‖ₑ ^ p.toReal := by
  rw [ENNReal.ofReal_rpow_of_nonneg (PiLp.norm_nonneg' _) hp.le, norm_rpow_eq_sum hp,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]

end PiLp
