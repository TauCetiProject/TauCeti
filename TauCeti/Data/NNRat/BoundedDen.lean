/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.NNRat

/-!
# Nonnegative rationals of bounded denominator

The nonnegative rationals whose denominators are at most `D` lie in finitely many discrete
progressions `ℕ / d`, `d ≤ D`, so they form a well-founded set (`NNRat.isWF_setOf_den_le`). This is
what makes an invariant with rational entries of bounded denominator unable to decrease forever.
-/

public section

namespace NNRat

/-- The nonnegative rationals with denominator at most `D` form a well-founded set. -/
theorem isWF_setOf_den_le (D : ℕ) : {q : ℚ≥0 | q.den ≤ D}.IsWF := by
  have h (d : ℕ) : (Set.range fun m : ℕ ↦ (m : ℚ≥0) / d).IsWF := by
    rw [← Set.image_univ]
    exact ((Set.IsPWO.of_linearOrder _).image_of_monotone fun m m' hmm' ↦ by
      gcongr
      exact Nat.cast_nonneg _).isWF
  refine ((Finset.isWF_sup (Finset.range (D + 1))).mpr fun d _ ↦ h d).mono fun q hq ↦ ?_
  rw [Finset.sup_set_eq_biUnion]
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)))
    ⟨q.num, num_div_den q⟩

end NNRat
