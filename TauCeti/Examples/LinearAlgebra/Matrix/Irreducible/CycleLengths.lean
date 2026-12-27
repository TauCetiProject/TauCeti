/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.LinearAlgebra.Matrix.Irreducible.CycleLengths
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Irreducible.PositiveEntries

/-!
# Cycle lengths and periods of small matrices

Examples for `Matrix.period_eq_setGcd_cycleLengths`, which identifies the period of every index of
an irreducible matrix with the gcd of the lengths of its simple directed cycles.

* `[[0, 1, 0], [1, 0, 1], [1, 0, 0]]` has the cycles `0 → 1 → 0` and `0 → 1 → 2 → 0`, so every
  index has period `gcd(2, 3) = 1`, although the shortest closed walk at `0` has length `2`: the
  period is a gcd, not a least return time.
* `[[1, 0], [0, 0]]` is not irreducible. Its only cycle is the loop at the first index, so the gcd
  of its cycle lengths is `1`, while the second index, which has no closed walk, has period `0`.
* `[[1, 0, 0], [0, 0, 1], [0, 1, 0]]` is not irreducible either. Its indices have the positive
  periods `1`, `2`, `2`, so they differ, and the gcd of its cycle lengths is `1`.
-/

public section

namespace TauCeti.CycleLengthsExamples

open Matrix

/-! ### Cycles of lengths two and three -/

/-- The matrix with the cycles `0 → 1 → 0` and `0 → 1 → 2 → 0`. -/
def twoThreeCycles : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, 1; 1, 0, 0]

/-- The matrix `[[0, 1, 0], [1, 0, 1], [1, 0, 0]]` is irreducible. -/
theorem isIrreducible_twoThreeCycles : twoThreeCycles.IsIrreducible :=
  isIrreducible_of_forall_pos_add_one
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [twoThreeCycles])
    fun i ↦ by fin_cases i <;> simp [twoThreeCycles]

/-- The cycle `0 → 1 → 0` has length two. -/
theorem two_mem_cycleLengths_twoThreeCycles : 2 ∈ twoThreeCycles.cycleLengths :=
  mem_cycleLengths.mpr ⟨two_pos, ![0, 1], by decide, fun t ↦ by
    fin_cases t <;> simp [twoThreeCycles, finRotate_apply]⟩

/-- The cycle `0 → 1 → 2 → 0` has length three. -/
theorem three_mem_cycleLengths_twoThreeCycles : 3 ∈ twoThreeCycles.cycleLengths :=
  mem_cycleLengths.mpr ⟨three_pos, ![0, 1, 2], by decide, fun t ↦ by
    fin_cases t <;> simp [twoThreeCycles, finRotate_apply]⟩

/-- Every index of `[[0, 1, 0], [1, 0, 1], [1, 0, 0]]` has period `gcd(2, 3) = 1`. -/
theorem period_twoThreeCycles (i : Fin 3) : twoThreeCycles.period i = 1 := by
  rw [period_eq_setGcd_cycleLengths isIrreducible_twoThreeCycles i]
  exact Nat.dvd_one.mp <| (Nat.dvd_add_right (Nat.setGcd_dvd_of_mem
    two_mem_cycleLengths_twoThreeCycles)).mp (Nat.setGcd_dvd_of_mem
      three_mem_cycleLengths_twoThreeCycles)

/-- The shortest closed walk at the index `0` of `[[0, 1, 0], [1, 0, 1], [1, 0, 0]]` has length
two, while the period of this index is one. -/
theorem isLeast_returnLengths_twoThreeCycles : IsLeast (twoThreeCycles.returnLengths 0) 2 := by
  refine ⟨mem_returnLengths.mpr
    ⟨two_pos, by simp [twoThreeCycles, sq, Matrix.mul_apply, Fin.sum_univ_three]⟩, fun k hk ↦ ?_⟩
  obtain ⟨hk, hpos⟩ := mem_returnLengths.mp hk
  by_contra! h
  obtain rfl : k = 1 := by lia
  simp [twoThreeCycles] at hpos

/-! ### A loop and an index without closed walks -/

/-- The matrix `[[1, 0], [0, 0]]`, with a loop at the first index and no other positive entry. -/
def loopOnly : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 0]

/-- The entries of the matrix `[[1, 0], [0, 0]]`. -/
theorem loopOnly_eq : loopOnly = !![1, 0; 0, 0] :=
  (rfl)

/-- The matrix `[[1, 0], [0, 0]]` is idempotent. -/
theorem isIdempotentElem_loopOnly : IsIdempotentElem loopOnly := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loopOnly, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first index of `[[1, 0], [0, 0]]` has period one, through its loop. -/
theorem period_loopOnly_zero : loopOnly.period 0 = 1 :=
  period_eq_one_of_pos (by simp [loopOnly])

/-- The second index of `[[1, 0], [0, 0]]` has no closed walk, hence period zero. -/
theorem period_loopOnly_one : loopOnly.period 1 = 0 := by
  refine period_eq_zero_iff.mpr (Set.eq_empty_of_forall_notMem fun k hk ↦ ?_)
  obtain ⟨hk, hpos⟩ := mem_returnLengths.mp hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [isIdempotentElem_loopOnly.pow_succ_eq] at hpos
  simp [loopOnly] at hpos

/-- The gcd of the cycle lengths of `[[1, 0], [0, 0]]` is one, the length of its loop. -/
theorem setGcd_cycleLengths_loopOnly : Nat.setGcd loopOnly.cycleLengths = 1 :=
  Nat.dvd_one.mp <| Nat.setGcd_dvd_of_mem <|
    mem_cycleLengths.mpr ⟨one_pos, ![0], by decide, fun t ↦ by simp [loopOnly]⟩

/-- The matrix `[[1, 0], [0, 0]]` is not irreducible: the period of an irreducible matrix is at
least one. -/
theorem not_isIrreducible_loopOnly : ¬loopOnly.IsIrreducible := fun h ↦ by
  simpa [period_loopOnly_one] using (period_mem_Icc h 1).1

/-! ### A loop beside a 2-cycle -/

/-- The matrix `[[1, 0, 0], [0, 0, 1], [0, 1, 0]]`: a loop at `0` beside the 2-cycle `1 ⇄ 2`. -/
def loopSwap : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- The square of `[[1, 0, 0], [0, 0, 1], [0, 1, 0]]` is the identity. -/
theorem loopSwap_sq : loopSwap ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loopSwap, sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- The index `0` of `[[1, 0, 0], [0, 0, 1], [0, 1, 0]]` has period one, through its loop. -/
theorem period_loopSwap_zero : loopSwap.period 0 = 1 :=
  period_eq_one_of_pos (by simp [loopSwap])

/-- The indices `1` and `2` of `[[1, 0, 0], [0, 0, 1], [0, 1, 0]]` have period two. -/
theorem period_loopSwap_of_ne_zero {i : Fin 3} (hi : i ≠ 0) : loopSwap.period i = 2 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (k := 2) (by simp [loopSwap_sq]))
    (dvd_period_iff_forall_mem_returnLengths.mpr fun k hk ↦ ?_)
  rw [mem_returnLengths, pow_eq_pow_mod k loopSwap_sq] at hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · rw [h, pow_one] at hk
    fin_cases i <;> simp [loopSwap] at hi hk

/-- The gcd of the cycle lengths of `[[1, 0, 0], [0, 0, 1], [0, 1, 0]]` is one, the length of its
loop, and it differs from the period of the indices `1` and `2`. -/
theorem setGcd_cycleLengths_loopSwap : Nat.setGcd loopSwap.cycleLengths = 1 :=
  Nat.dvd_one.mp <| Nat.setGcd_dvd_of_mem <|
    mem_cycleLengths.mpr ⟨one_pos, ![0], by decide, fun t ↦ by simp [loopSwap]⟩

/-- The matrix `[[1, 0, 0], [0, 0, 1], [0, 1, 0]]` is not irreducible: its indices do not all have
the same period. -/
theorem not_isIrreducible_loopSwap : ¬loopSwap.IsIrreducible := fun h ↦ by
  simpa [period_loopSwap_zero, period_loopSwap_of_ne_zero] using
    period_eq_period_of_isIrreducible h 0 1

end TauCeti.CycleLengthsExamples
