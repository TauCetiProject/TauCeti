/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One-sided prime remainder bound from the two-cutoff identity

The total remainder for a prime sum with two cutoffs combines the short-cutoff remainder `R`
with the two remainders `Rq` and `R₁` at the large cutoff. An upper bound on the total gives
an upper bound on `R`. Keep the exact signed error first. If the ratio of the two place counts
is at most `L`, a nonnegative budget `E` gives a main term `L * E / m`. For `L = log b`,
a fifth power in the total bound then gives a sixth power in the individual bound.

The identity and normalization are those of `New.Data.primeRemainder_le` in lsernau/grh-lean,
`grh/src/New/Reduction/OneSidedBound.lean` at `72fead1`.
-/

public section

namespace TauCeti

/-- The exact two-cutoff comparison. The budget `E` per place may be signed.
Keeping the ratio `A / B` and both signs postpones all absolute-value estimates. -/
theorem two_cutoff_le_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {a m A B E R Rq R₁ rem : 𝕜} (ha : 0 < a) (hm : 0 < m) (hB : 0 < B)
    (hrem : rem = a * (B * (R - Rq) + A * R₁)) :
    m * rem ≤ A * a * E ↔ R ≤ Rq + A / B * (E / m - R₁) := by
  rw [hrem, show m * (a * (B * (R - Rq) + A * R₁)) =
    m * (B * (R - Rq) + A * R₁) * a by ac_rfl, show A * a * E = A * E * a by ac_rfl,
    mul_le_mul_iff_left₀ ha]
  field_simp
  constructor <;> intro h <;> linear_combination h

/-- With a nonnegative budget `E` per place, the short-cutoff main term costs
at most `L * E / m`. The argument applies to any dependence of `E` on the scale. -/
theorem primeRemainder_le_of_two_cutoff_identity {𝕜 : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {a m A B E L R Rq R₁ rem : 𝕜} (ha : 0 < a) (hm : 0 < m) (hA : 0 ≤ A)
    (hB : 0 < B) (hE : 0 ≤ E) (hshare : A ≤ B * L)
    (hrem : rem = a * (B * (R - Rq) + A * R₁)) (hmain : m * rem ≤ A * a * E) :
    R ≤ L * E / m + |Rq| + L * |R₁| := by
  have hratio : A / B ≤ L := (div_le_iff₀ hB).mpr (by simpa [mul_comm] using hshare)
  calc
    R ≤ Rq + A / B * (E / m - R₁) := (two_cutoff_le_iff ha hm hB hrem).mp hmain
    _ ≤ |Rq| + A / B * (E / m + |R₁|) := by
      rewrite [sub_eq_add_neg]
      exact add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (neg_le_abs _)) (div_nonneg hA hB.le))
    _ ≤ |Rq| + L * (E / m + |R₁|) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio
        (add_nonneg (div_nonneg hE hm.le) (abs_nonneg _)))
    _ = _ := by ring

end TauCeti
