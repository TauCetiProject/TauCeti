/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# First-order recursions with vanishing multipliers

Let `x (n + 1) + r n • x n` converge to `c`, where the multipliers `r n` tend to zero. Then `x`
converges to `c`, whatever its initial value. The point is that `x` is not assumed to be bounded.

## Main results

* `Filter.Tendsto.tendsto_of_tendsto_add_smul`: the convergence of `x`.
-/

public section

open Filter
open scoped Topology

namespace Filter.Tendsto

/-- If `x (n + 1) + r n • x n` tends to `c` and `r n` tends to `0`, then `x n` tends to `c`. -/
theorem tendsto_of_tendsto_add_smul {R E : Type*} [PseudoMetricSpace R] [Zero R]
    [SeminormedAddGroup E] [SMulZeroClass R E] [IsBoundedSMul R E]
    {r : ℕ → R} {x : ℕ → E} {c : E} (hr : Tendsto r atTop (𝓝 0))
    (hx : Tendsto (fun n ↦ x (n + 1) + r n • x n) atTop (𝓝 c)) :
    Tendsto x atTop (𝓝 c) := by
  -- For `dist (r n) 0 ≤ 1 / 2` and the sums have norm ≤ `C`, `max ‖x N‖ (2 C)` propagates.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hr.dist tendsto_const_nhds).eventually_le_const
    (by norm_num : dist (0 : R) 0 < 1 / 2)).and (hx.norm.eventually_le_const (lt_add_one ‖c‖)))
  have hnorm (n : ℕ) : ‖r n • x n‖ ≤ dist (r n) 0 * ‖x n‖ := by
    simpa using dist_smul_pair (r n) (x n) 0
  have hbound : ∀ n ≥ N, ‖x n‖ ≤ max ‖x N‖ (2 * (‖c‖ + 1)) := by
    refine Nat.le_induction (le_max_left _ _) fun n hn ih ↦ ?_
    have h₁ : ‖x (n + 1)‖ ≤ ‖x (n + 1) + r n • x n‖ + ‖r n • x n‖ := norm_le_add_norm_add _ _
    have h₂ : ‖r n • x n‖ ≤ 1 / 2 * max ‖x N‖ (2 * (‖c‖ + 1)) :=
      (hnorm n).trans (by gcongr; exact (hN n hn).1)
    linarith [(hN n hn).2, le_max_right ‖x N‖ (2 * (‖c‖ + 1))]
  apply (tendsto_add_atTop_iff_nat 1).1
  apply hx.congr_dist
  simp only [dist_eq_norm_neg_add', neg_add_cancel_left]
  refine squeeze_zero' (g := fun n => dist (r n) 0 * max ‖x N‖ (2 * (‖c‖ + 1)))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · exact eventually_atTop.2 ⟨N, fun n hn =>
      (hnorm n).trans (mul_le_mul_of_nonneg_left (hbound n hn) dist_nonneg)⟩
  · simpa using (hr.dist (tendsto_const_nhds (x := 0))).mul_const (max ‖x N‖ (2 * (‖c‖ + 1)))

end Filter.Tendsto
