/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period

import TauCeti.Combinatorics.Network.ClosedWalkLengths
import TauCeti.Combinatorics.Quiver.Path.Power

/-!
# The period as the gcd of cycle lengths

A simple directed cycle of a square matrix is a cyclically ordered nonempty sequence of
distinct indices, with positive entries from each index to its successor. For an irreducible
matrix, the gcd of the lengths of these cycles is exactly the period of any index. Together
with the bounds on the period, this gives a description using only cycles of bounded length.

The proof uses the directed cycle decomposition of closed walks in
`TauCeti.ArrowWalk.dvd_length_of_dvd_cycle_lengths`.

## References

* M. Boyle, *Notes on the Perron–Frobenius theory of nonnegative matrices*, Definition 3.2.
-/

public section

namespace Matrix

variable {n R : Type*}

section CycleLengths

variable [Zero R] [LT R] {A : Matrix n n R} {k : ℕ}

/-- The positive lengths of simple directed cycles in the graph of positive entries of `A`. -/
def cycleLengths (A : Matrix n n R) : Set ℕ :=
  {k | 0 < k ∧ ∃ c : Fin k → n, Function.Injective c ∧
    ∀ t, 0 < A (c t) (c (finRotate k t))}

/-- Membership means there is a positive-length cycle with distinct indices. -/
@[simp]
theorem mem_cycleLengths : k ∈ A.cycleLengths ↔
    0 < k ∧ ∃ c : Fin k → n, Function.Injective c ∧
      ∀ t, 0 < A (c t) (c (finRotate k t)) :=
  Iff.rfl

/-- Every cycle length is at most the number of indices. -/
theorem le_card_of_mem_cycleLengths [Fintype n] (h : k ∈ A.cycleLengths) :
    k ≤ Fintype.card n := by
  obtain ⟨-, c, hc, -⟩ := mem_cycleLengths.mp h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hc

end CycleLengths

section ReturnLengths

variable [Fintype n] [DecidableEq n] [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
  {A : Matrix n n R} {k : ℕ}

/-- Each length of a simple cycle of a nonnegative matrix is a return length at some index. -/
theorem exists_mem_returnLengths_of_mem_cycleLengths (hA : ∀ i j, 0 ≤ A i j)
    (hk : k ∈ A.cycleLengths) : ∃ i, k ∈ A.returnLengths i := by
  obtain ⟨hk, c, -, hc⟩ := mem_cycleLengths.mp hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact ⟨c 0, (succ_mem_returnLengths_iff hA).mpr
    ⟨c, rfl, by simpa only [finRotate_apply] using hc⟩⟩

/-- The gcd of all simple cycle lengths of a nonnegative matrix divides the period of every
index, including indices in a reducible matrix. -/
theorem setGcd_cycleLengths_dvd_period (hA : ∀ i j, 0 ≤ A i j) (i : n) :
    Nat.setGcd A.cycleLengths ∣ A.period i := by
  let : Quiver n := ⟨fun j l ↦ PLift (0 < A j l)⟩
  apply dvd_period_iff_forall_mem_returnLengths.mpr
  intro k hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (mem_returnLengths.mp hk).1.ne'
  obtain ⟨c, -, hc⟩ := (succ_mem_returnLengths_iff hA).mp hk
  obtain ⟨p, hp⟩ := TauCeti.exists_path_length_eq_of_step c (fun t ↦ PLift.up (hc t))
  rw [Nat.succ_eq_add_one, ← hp]
  apply TauCeti.ArrowWalk.dvd_length_of_dvd_cycle_lengths
    (Q := fun j l : n ↦ PLift (0 < A j l)) p
  intro j q hq
  obtain ⟨c, hc, hstep⟩ := hq.exists_injective_finRotate
  exact Nat.setGcd_dvd_of_mem (mem_cycleLengths.mpr
    ⟨((TauCeti.ArrowWalk.isCycle_def q).mp hq).1, c, hc,
      fun t ↦ (hstep t).some.down⟩)

end ReturnLengths

section Period

variable [Fintype n] [DecidableEq n] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
  {A : Matrix n n R}

/-- **The period as a gcd of cycle lengths.** For an irreducible matrix the period of every
index is the gcd of the lengths of all simple directed cycles in the graph of positive entries. -/
theorem period_eq_setGcd_cycleLengths (hA : A.IsIrreducible) (i : n) :
    A.period i = Nat.setGcd A.cycleLengths := by
  apply Nat.dvd_antisymm _ (setGcd_cycleLengths_dvd_period hA.nonneg i)
  apply Nat.dvd_setGcd_iff.mpr
  intro k hk
  obtain ⟨j, hj⟩ := exists_mem_returnLengths_of_mem_cycleLengths hA.nonneg hk
  rw [period_eq_period_of_isIrreducible hA i j]
  exact period_dvd_of_mem_returnLengths hj

end Period

end Matrix
