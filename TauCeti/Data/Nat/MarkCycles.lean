/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Data.Nat.Bit.Field
import TauCeti.Data.Nat.Bitwise

/-!
# Marking the cycles of a function on the natural numbers

To check that every number below `n` is a periodic point of period `p` of a function
`f : ℕ → ℕ`, it is not necessary to iterate `f` from each of them, which evaluates `f` at `p * n`
arguments. This file walks along the cycles instead. A set of numbers is held as a bit mask.
`Nat.markCycle` follows `f` from one number `x` for `p` steps and, if it comes back to `x`, marks
the numbers it has passed. `Nat.markCycles` does this for every number below `n` that is not
marked yet, and skips the numbers that are marked already. Starting from the empty mask `0`, a
number is marked in the end exactly when it lies on the first `p` steps from a periodic point of
period `p` below `n`, and every marked number is itself a periodic point of period `p`. Starting
from another mask `m`, a number is marked in the end exactly when it is marked in `m` or lies on
such a walk, provided that `m` is closed under the walks: every number marked in `m` has the first
`p` numbers of its walk marked in `m`. Without this the walk from a number marked in `m` is
skipped although its cycle may not be marked. The function `f` is evaluated at `p` arguments for
each walk, so once at each number when `f` permutes the numbers below `n` in cycles of length `p`
and the initial mask is empty.

Both functions are written for the kernel: with the operations of `ℕ` applied without notation,
and with every intermediate number passed through `Nat.force`, so that the kernel reduces it to a
numeral before it continues. The intended use is to certify a power relation of an element of a
large permutation group from its images.

## Main definitions

* `Nat.markCycle`: the mask `m` with the first `p` numbers on the walk along `f` from `x` marked,
  if the walk returns to `x` after `p` steps.
* `Nat.markCycles`: the mask obtained by walking from every number below `n` that is not marked.

## Main results

* `Nat.testBit_markCycle_iff`: the bits of `Nat.markCycle f p x m`.
* `Nat.testBit_markCycles_iff`, `Nat.testBit_markCycles_zero_iff`: the bits of
  `Nat.markCycles f p n m`, for a mask `m` closed under the walks and for the empty mask.
* `Nat.isPeriodicPt_of_testBit_markCycles`: every number marked in `Nat.markCycles f p n 0` is a
  periodic point of `f` of period `p`.
* `Nat.isPeriodicPt_of_markCycles_add_one_eq_two_pow`: if `Nat.markCycles f p m 0` is `2 ^ n - 1`,
  the mask of all the numbers below `n`, then every number below `n` is a periodic point of `f` of
  period `p`. The walks start below `m`, which may be smaller than `n`.
* `Function.Semiconj.isPeriodicPt_of_markCycles_add_one_eq_two_pow`: the same for a function on
  `Fin n` that acts on the values as `f`.
-/

public section

namespace Nat

variable {f : ℕ → ℕ} {p : ℕ}

/-- **The mask `m` with one cycle of `f` marked.** `Nat.markCycle f p x m` walks from `x` along
`f` for `p` steps. If the walk ends at `x`, the result is `m` with the bits of the numbers
`x, f x, …, f^[p - 1] x` set; otherwise it is `m` (`Nat.testBit_markCycle_iff`). -/
@[expose]
def markCycle (f : ℕ → ℕ) (p x m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun y m' ↦ bif Nat.beq y x then m' else m)
    (fun _ loop y m' ↦ force (f y) fun z ↦ force (Nat.lor m' (Nat.shiftLeft 1 y)) (loop z)) p x m

/-- The walk of `Nat.markCycle` from an arbitrary number `y` with an arbitrary mask `m'` of the
numbers passed so far: after `k` steps it returns `m'` with `y, f y, …, f^[k - 1] y` marked if
it has arrived at `x`, and the initial mask `m` otherwise. -/
private theorem testBit_markCycle_loop_iff (f : ℕ → ℕ) (x m z : ℕ) (k y m' : ℕ) :
    (Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun y m' ↦ bif Nat.beq y x then m' else m)
      (fun _ loop y m' ↦ force (f y) fun z ↦ force (Nat.lor m' (Nat.shiftLeft 1 y)) (loop z))
      k y m').testBit z ↔
      if f^[k] y = x then m'.testBit z ∨ ∃ i < k, f^[i] y = z else m.testBit z := by
  induction k generalizing y m' with
  | zero => rcases eq_or_ne y x with h | h <;> simp [h]
  | succ k ih =>
    -- Unfold one step of the recursion, which evaluates `f y` and marks `y`.
    dsimp only
    rw [force_eq, force_eq, ih]
    simp only [Function.iterate_succ_apply, Nat.lor_eq, Nat.shiftLeft_eq', Nat.one_shiftLeft,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      Nat.exists_lt_succ_left, Function.iterate_zero, id_eq, or_assoc]

/-- **The bits of `Nat.markCycle`.** A number is marked in `Nat.markCycle f p x m` exactly when
it is marked in `m`, or `x` is a periodic point of `f` of period `p` and the number is one of
`x, f x, …, f^[p - 1] x`. -/
theorem testBit_markCycle_iff {x m z : ℕ} :
    (markCycle f p x m).testBit z ↔
      m.testBit z ∨ Function.IsPeriodicPt f p x ∧ ∃ i < p, f^[i] x = z := by
  rw [markCycle, testBit_markCycle_loop_iff]
  split_ifs with h <;> simp [Function.IsPeriodicPt, Function.IsFixedPt, h]

/-- **The mask `m` after the walks along `f` from the unmarked numbers below `n`.** For
`x = n - 1, …, 0` in turn, `Nat.markCycles f p n m` replaces the mask by its `Nat.markCycle` at
`x`, and skips `x` if it is marked already. A number marked in `m` is therefore never a starting
point, and the result need not contain the other numbers of its cycle. If every number marked in
`m` has the first `p` numbers of its walk marked in `m`, the numbers marked in the end are those
of `m` and those on the first `p` steps from the periodic points of `f` of period `p` below `n`
(`Nat.testBit_markCycles_iff`). In particular this holds for the empty mask `0`
(`Nat.testBit_markCycles_zero_iff`). -/
@[expose]
def markCycles (f : ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | n + 1, m =>
    force (bif Nat.beq (Nat.land 1 (Nat.shiftRight m n)) 0 then markCycle f p n m else m)
      (markCycles f p n)

@[simp]
theorem markCycles_zero (f : ℕ → ℕ) (p m : ℕ) : markCycles f p 0 m = m := by
  rw [markCycles]

theorem markCycles_succ (f : ℕ → ℕ) (p n m : ℕ) :
    markCycles f p (n + 1) m =
      markCycles f p n (if m.testBit n then m else markCycle f p n m) := by
  rw [markCycles, force_eq, beq_land_one_shiftRight_zero]
  cases m.testBit n <;> simp

/-- **The bits of `Nat.markCycles`.** Let `m` be a mask in which every marked number has the
first `p` numbers of its walk marked. A number is marked in `Nat.markCycles f p n m` exactly when
it is marked in `m` or is one of `x, f x, …, f^[p - 1] x` for a periodic point `x` of `f` of
period `p` below `n`. -/
theorem testBit_markCycles_iff {n m : ℕ}
    (hm : ∀ z, m.testBit z → ∀ i < p, m.testBit (f^[i] z)) {z : ℕ} :
    (markCycles f p n m).testBit z ↔
      m.testBit z ∨ ∃ x < n, Function.IsPeriodicPt f p x ∧ ∃ i < p, f^[i] x = z := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [markCycles_succ, Nat.exists_lt_succ_right]
    by_cases hn : m.testBit n
    · -- The number `n` is marked already, so its cycle is marked and the mask does not change.
      rw [ite_eq_left hn, ih hm]
      refine ⟨fun h ↦ h.imp_right Or.inl, fun h ↦ ?_⟩
      rcases h with h | h | ⟨-, i, hi, rfl⟩
      exacts [Or.inl h, Or.inr h, Or.inl (hm n hn i hi)]
    · -- Otherwise the walk from `n` is added, and the new mask is closed under the walks too.
      rw [ite_eq_right hn, ih fun y hy i hi ↦ ?_, testBit_markCycle_iff]
      · exact or_assoc.trans (or_congr_right or_comm)
      · rcases testBit_markCycle_iff.mp hy with hy | ⟨hpn, j, -, rfl⟩
        · exact testBit_markCycle_iff.mpr (Or.inl (hm y hy i hi))
        · refine testBit_markCycle_iff.mpr (Or.inr ⟨hpn, (i + j) % p,
            Nat.mod_lt _ (Nat.zero_lt_of_lt hi), ?_⟩)
          rw [hpn.iterate_mod_apply, Function.iterate_add_apply]

/-- **The bits of `Nat.markCycles` on the empty mask.** A number is marked in
`Nat.markCycles f p n 0` exactly when it is one of `x, f x, …, f^[p - 1] x` for a periodic point
`x` of `f` of period `p` below `n`. -/
theorem testBit_markCycles_zero_iff {n z : ℕ} :
    (markCycles f p n 0).testBit z ↔
      ∃ x < n, Function.IsPeriodicPt f p x ∧ ∃ i < p, f^[i] x = z := by
  simpa using testBit_markCycles_iff (f := f) (p := p) (n := n) (m := 0) (by simp) (z := z)

/-- Every number marked in `Nat.markCycles f p n 0` is a periodic point of `f` of period `p`. -/
theorem isPeriodicPt_of_testBit_markCycles {n z : ℕ} (h : (markCycles f p n 0).testBit z) :
    Function.IsPeriodicPt f p z := by
  obtain ⟨x, -, hx, i, -, rfl⟩ := testBit_markCycles_zero_iff.mp h
  exact hx.apply_iterate i

/-- **A certificate that the numbers below `n` are periodic points of period `p`.** If
`Nat.markCycles f p m 0` is `2 ^ n - 1`, the mask of all the numbers below `n`, then each of them
is a periodic point of `f` of period `p`. The walks start at numbers below `m`. If `p` is positive
and `f` permutes the numbers below `n` in cycles of lengths dividing `p`, then every `m ≤ n` above
the smallest number of each cycle will do, and a smaller `m` saves the kernel the tests of the
numbers from `m` on. When `p`, `m` and `n` are numerals and the kernel reduces `f` to a numeral at
every number the walks visit, the hypothesis is an equation between numerals that the kernel
decides, evaluating `f` at `p` arguments for each walk. -/
theorem isPeriodicPt_of_markCycles_add_one_eq_two_pow {m n x : ℕ}
    (h : markCycles f p m 0 + 1 = 2 ^ n) (hx : x < n) : Function.IsPeriodicPt f p x := by
  refine isPeriodicPt_of_testBit_markCycles (n := m) ?_
  rw [Nat.eq_sub_of_add_eq h, Nat.testBit_two_pow_sub_one, decide_eq_true hx]

end Nat

/-- **A certificate that the elements of `Fin n` are periodic points of period `p`.** Let `f` be a
function on `Fin n` that acts on the values as `g : ℕ → ℕ`. If `Nat.markCycles g p m 0` is
`2 ^ n - 1`, then every element of `Fin n` is a periodic point of `f` of period `p`. The walks start
below `m`, as in `Nat.isPeriodicPt_of_markCycles_add_one_eq_two_pow`. -/
theorem Function.Semiconj.isPeriodicPt_of_markCycles_add_one_eq_two_pow
    {p m n : ℕ} {f : Fin n → Fin n} {g : ℕ → ℕ}
    (hf : Function.Semiconj Fin.val f g) (h : Nat.markCycles g p m 0 + 1 = 2 ^ n) (x : Fin n) :
    Function.IsPeriodicPt f p x :=
  Fin.ext <| ((hf.iterate_right p).eq x).trans
    (Nat.isPeriodicPt_of_markCycles_add_one_eq_two_pow h x.isLt).eq
