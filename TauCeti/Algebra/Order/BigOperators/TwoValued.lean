/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Upper bound of a two-valued sum

If a sum over `s` takes the value `hi` at the indices with `P` and the value `lo ≤ hi` at the
other indices, and at most a proportion `p` of the indices of `s` satisfy `P`, then the sum is
at most `#s * (p * hi + (1 - p) * lo)` (`Finset.sum_ite_le_card_mul_of_card_filter_le`).
-/

public section

open Finset

namespace Finset

/-- A two-valued sum is at most `#s` times the mixture of its two values with the weight `p` on
the larger value, if at most a proportion `p` of the indices take the larger value. -/
theorem sum_ite_le_card_mul_of_card_filter_le {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (P : ι → Prop) [DecidablePred P] {p lo hi : K}
    (hlh : lo ≤ hi) (hP : (#{i ∈ s | P i} : K) ≤ p * #s) :
    ∑ i ∈ s, (if P i then hi else lo) ≤ #s * (p * hi + (1 - p) * lo) := by
  rw [sum_ite_eq_card_nsmul_add, nsmul_eq_mul, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hP (sub_nonneg.2 hlh)]

end Finset
