/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Data.Nat.SumRange
import TauCeti.Data.Set.Card

/-!
# Counting points of `Fin n` by evaluation in the kernel

The number of points of `Fin n` with a decidable property is a sum of zeros and ones over the
numbers below `n` (`Fin.ncard_setOf_eq_sumRange`). With the sum written as `Nat.sumRange`, a
statement `{x : Fin n | p x}.ncard = k` for given `n`, `p` and `k` becomes one that
`decide +kernel` checks in one pass over these numbers, without unfolding the finite set of all
points of `Fin n`.
-/

public section

/-- For `n ≠ 0`, the number of points of `Fin n` with the property `p` is a sum that the kernel
evaluates in few reduction steps. Rewrite with this lemma before `decide +kernel`. -/
theorem Fin.ncard_setOf_eq_sumRange {n : ℕ} [NeZero n] (p : Fin n → Prop) [DecidablePred p] :
    {x | p x}.ncard = Nat.sumRange (fun k ↦ if p (Fin.ofNat n k) then 1 else 0) n := by
  rw [Nat.sumRange_eq_sum_range, ← Finset.card_filter, ← Fin.ncard_setOf_val]
  simp
