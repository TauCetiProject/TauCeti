/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.NumberTheory.EgyptianFraction
public import TauCeti.NumberTheory.SylvesterSequence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Egyptian fraction identity of Sylvester's sequence

Let `s` be Sylvester's sequence `2, 3, 7, 43, …` (`Nat.sylvester`). The reciprocals of its first
`k` terms sum to `1 - 1 / (s k - 1)`:

`1 / s 0 + ⋯ + 1 / s (k - 1) = 1 - 1 / (s k - 1)`,

because `1 / s k = 1 / (s k - 1) - 1 / (s (k + 1) - 1)`, which is the recursion
`s (k + 1) - 1 = s k (s k - 1)`, and the sum telescopes from `1 / (s 0 - 1) = 1`. Hence the
first `k` terms are an Egyptian fraction expansion of `1 - 1 / (s k - 1)`, the reciprocals of all
the terms sum to `1`, and `s k` is the greedy choice for the remainder:
`s k = ⌊1 / (1 - (1 / s 0 + ⋯ + 1 / s (k - 1)))⌋ + 1`, the least denominator of a unit fraction
strictly below the remainder.

## Main results

* `Nat.one_div_sylvester_eq_sub`: `1 / s k = 1 / (s k - 1) - 1 / (s (k + 1) - 1)`.
* `Nat.sum_range_one_div_sylvester`: `∑ j ∈ range k, 1 / s j = 1 - 1 / (s k - 1)`, in a field of
  characteristic zero.
* `Nat.isEgyptianExpansion_image_sylvester`: the first `k` terms are an Egyptian fraction
  expansion of `1 - 1 / (s k - 1)`.
* `Nat.sylvester_eq_natFloor_inv_add_one`: the greedy clause.
* `TauCeti.hasSum_one_div_sylvester`, `TauCeti.tsum_one_div_sylvester`: the reciprocals of all the
  terms sum to `1`.

## References

* M. B. Nathanson, *Underapproximation by Egyptian fractions*, §1, Theorem 1 and Corollary 1.
-/

public section

open Finset Filter

namespace Nat

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- The terms of Sylvester's sequence are nonzero in a field of characteristic zero. -/
private theorem cast_sylvester_ne_zero (k : ℕ) : (sylvester k : K) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero fun h ↦ by
    have := two_le_sylvester k
    omega).ne'

/-- `s k - 1` is nonzero in a field of characteristic zero. -/
private theorem cast_sylvester_sub_one_ne_zero (k : ℕ) : (sylvester k : K) - 1 ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have h1 : sylvester k = 1 := Nat.cast_injective (R := K) (h.trans Nat.cast_one.symm)
  have := two_le_sylvester k
  omega

omit [CharZero K] in
/-- The recursion of Sylvester's sequence in a field: `s (k + 1) - 1 = s k (s k - 1)`. -/
theorem cast_sylvester_succ_sub_one (k : ℕ) :
    (sylvester (k + 1) : K) - 1 = sylvester k * (sylvester k - 1) := by
  have h := congrArg (Nat.cast : ℕ → K) (sylvester_succ_add_sylvester k)
  push_cast at h
  linear_combination h

/-- `1 / s k = 1 / (s k - 1) - 1 / (s (k + 1) - 1)`: the telescoping step. -/
theorem one_div_sylvester_eq_sub (k : ℕ) :
    (1 : K) / sylvester k = 1 / ((sylvester k : K) - 1) - 1 / ((sylvester (k + 1) : K) - 1) := by
  have h0 := cast_sylvester_ne_zero (K := K) k
  have h1 := cast_sylvester_sub_one_ne_zero (K := K) k
  rw [cast_sylvester_succ_sub_one]
  field_simp

/-- **The Egyptian fraction identity of Sylvester's sequence.** For every `k`,
`∑ j ∈ range k, 1 / s j = 1 - 1 / (s k - 1)`, in a field of characteristic zero. -/
theorem sum_range_one_div_sylvester (k : ℕ) :
    ∑ j ∈ range k, (1 : K) / sylvester j = 1 - 1 / ((sylvester k : K) - 1) := by
  induction k with
  | zero => norm_num [sylvester_zero]
  | succ k ih =>
    rw [sum_range_succ, ih, one_div_sylvester_eq_sub]
    ring

end Field

/-- The first `k` terms of Sylvester's sequence are an Egyptian fraction expansion of
`1 - 1 / (s k - 1)`. -/
theorem isEgyptianExpansion_image_sylvester (k : ℕ) :
    Rat.IsEgyptianExpansion (1 - 1 / ((sylvester k : ℚ) - 1)) ((range k).image sylvester) := by
  rw [Rat.isEgyptianExpansion_iff, sum_image fun _ _ _ _ h ↦ sylvester_strictMono.injective h,
    sum_range_one_div_sylvester]
  refine ⟨fun h ↦ ?_, rfl⟩
  obtain ⟨j, -, hj⟩ := mem_image.1 h
  have := two_le_sylvester j
  omega

/-- **The greedy clause.** `s k` is one more than the integer part of the reciprocal of the
remainder `1 - ∑ j ∈ range k, 1 / s j`: the least `n` with `1 / n` strictly below the
remainder. -/
theorem sylvester_eq_natFloor_inv_add_one (k : ℕ) :
    sylvester k = ⌊(1 - ∑ j ∈ range k, (1 : ℚ) / sylvester j)⁻¹⌋₊ + 1 := by
  have h1 : 1 ≤ sylvester k := Nat.le_of_succ_le (two_le_sylvester k)
  rw [sum_range_one_div_sylvester, sub_sub_cancel, one_div, inv_inv, ← Nat.cast_one,
    ← Nat.cast_sub h1, Nat.floor_natCast, Nat.sub_add_cancel h1]

end Nat

namespace TauCeti

open Nat

/-- **The reciprocals of Sylvester's sequence sum to `1`.** -/
theorem hasSum_one_div_sylvester : HasSum (fun j : ℕ ↦ (1 : ℝ) / sylvester j) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ by positivity]
  simp_rw [sum_range_one_div_sylvester]
  have hs : Tendsto (fun k : ℕ ↦ (sylvester k : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp sylvester_strictMono.tendsto_atTop)
  have h0 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hs
  simpa using h0.const_sub 1

/-- The series of the reciprocals of Sylvester's sequence has sum `1`. -/
theorem tsum_one_div_sylvester : ∑' j : ℕ, (1 : ℝ) / sylvester j = 1 :=
  hasSum_one_div_sylvester.tsum_eq

end TauCeti

/-! ### Examples -/

/-- `1 / 2 + 1 / 3 + 1 / 7 + 1 / 43 = 1805 / 1806 = 1 - 1 / 1806`. -/
example : ∑ j ∈ range 4, (1 : ℚ) / Nat.sylvester j = 1805 / 1806 := by
  have h1 : Nat.sylvester 1 = 3 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Nat.sylvester_succ, Nat.sylvester_zero]
    norm_num
  have h2 : Nat.sylvester 2 = 7 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.sylvester_succ, h1]
    norm_num
  have h3 : Nat.sylvester 3 = 43 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.sylvester_succ, h2]
    norm_num
  have h4 : Nat.sylvester 4 = 1807 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.sylvester_succ, h3]
    norm_num
  rw [Nat.sum_range_one_div_sylvester, h4]
  norm_num
