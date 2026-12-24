/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The squared norm of a sum with boundedly many nonzero terms

If at most `N` terms of a family are nonzero, then the squared norm of its sum is at most `N` times
the sum of the squared norms of the terms (`HasSum.eNorm_sq_le_of_encard_le`). This is the
Cauchy-Schwarz inequality, in the form that is used for sums of functions with bounded overlap.
-/

public section

open Set
open scoped ENNReal

/-- If at most `N` terms of a family are nonzero, the squared norm of its sum is at most `N` times
the sum of the squared norms of the terms. -/
theorem HasSum.eNorm_sq_le_of_encard_le {ι E : Type*} [NormedAddCommGroup E] {f : ι → E} {s : E}
    (h : HasSum f s) {S : Set ι} (hf : ∀ i ∉ S, f i = 0) {N : ℕ} (hS : S.encard ≤ N) :
    ‖s‖ₑ ^ 2 ≤ N * ∑' i, ‖f i‖ₑ ^ 2 := by
  have hfin : S.Finite := finite_of_encard_le_coe hS
  have hN : hfin.toFinset.card ≤ N := by
    rw [hfin.encard_eq_coe_toFinset_card] at hS
    exact_mod_cast hS
  have hs : s = ∑ i ∈ hfin.toFinset, f i :=
    h.unique (hasSum_sum_of_ne_finset_zero fun i hi ↦ hf i fun hiS ↦ hi (hfin.mem_toFinset.2 hiS))
  have hreal : ‖s‖ ^ 2 ≤ N * ∑ i ∈ hfin.toFinset, ‖f i‖ ^ 2 := by
    calc ‖s‖ ^ 2 ≤ (∑ i ∈ hfin.toFinset, ‖f i‖) ^ 2 := by
          rw [hs]
          gcongr
          exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq.trans (by gcongr)
  have hsq (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
  calc ‖s‖ₑ ^ 2 ≤ ENNReal.ofReal (N * ∑ i ∈ hfin.toFinset, ‖f i‖ ^ 2) :=
        (hsq s).trans_le (ENNReal.ofReal_le_ofReal hreal)
    _ = N * ∑ i ∈ hfin.toFinset, ‖f i‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        simp only [hsq]
    _ ≤ N * ∑' i, ‖f i‖ₑ ^ 2 := by
        gcongr
        exact sum_le_tsum _
