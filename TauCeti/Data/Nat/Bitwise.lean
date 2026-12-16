/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Bitwise

/-!
# Bits of a bitwise operation accumulated over a list

A natural number assembled by folding a bitwise operation over a list, as a mask of chosen bits
is, can be read bit by bit: `Nat.testBit_foldl_or` says that a bit of the inclusive-or of an
initial value and the terms `f i`, for `i` in a list, is set exactly when it is set in the initial
value or in one of the terms.

`Nat.setBits?` accumulates the mask of the bits named by a list of natural numbers and fails when
a bit is named twice, so that evaluating it tests in one pass whether the list has a repeated
entry (`Nat.setBits?_eq_some_iff`, `Nat.testBit_of_setBits?_eq_some`).

A single bit can be tested by a shift and a mask applied without notation, which costs the kernel
fewer reduction steps than `Nat.testBit`; `Nat.land_one_shiftRight` and
`Nat.beq_land_one_shiftRight_zero` turn that spelling back into `Nat.testBit`. In the same way a
mask can be accumulated over the numbers below `n` by `Nat.rec` with the operations `Nat.lor` and
`Nat.land` themselves; `Nat.testBit_rec_lor` and `Nat.testBit_rec_land` read the bits of the
result.

A natural number is nonzero exactly when one of its bits is set (`Nat.ne_zero_iff_exists_testBit`),
which reads a test that a mask is nonzero as the existence of a point of the set it encodes;
`Nat.not_beq_zero_eq_true_iff_exists_testBit` is the same statement for the test `!Nat.beq n 0`
that the kernel evaluates.
-/

public section

namespace Nat

variable {α : Type*}

/-- A natural number is nonzero exactly when one of its bits is set. -/
theorem ne_zero_iff_exists_testBit {n : ℕ} : n ≠ 0 ↔ ∃ i, n.testBit i = true :=
  ⟨exists_testBit_of_ne_zero, fun ⟨i, hi⟩ hn ↦ by simp [hn] at hi⟩

/-- The test `!Nat.beq n 0` that `n` is nonzero, in the form the kernel evaluates in the fewest
reduction steps, holds exactly when one of the bits of `n` is set. -/
theorem not_beq_zero_eq_true_iff_exists_testBit {n : ℕ} :
    (!Nat.beq n 0) = true ↔ ∃ i, n.testBit i = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  exact ne_zero_iff_exists_testBit

/-- A bit of an inclusive-or accumulated over a list is set exactly when it is set in the initial
value or in one of the terms. -/
theorem testBit_foldl_or (f : α → ℕ) (l : List α) (a p : ℕ) :
    (l.foldl (fun acc i ↦ acc ||| f i) a).testBit p =
      (a.testBit p || l.any fun i ↦ (f i).testBit p) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, testBit_or, List.any_cons, Bool.or_assoc]

/-! ### Setting the bits named by a list -/

/-- **The mask `m` with the bits named by the list `l` set**, or `none` if one of them is set
already, in `m` or by an earlier entry of `l`. Evaluating `Nat.setBits? 0 l` tests in one pass
whether `l` has a repeated entry. -/
@[expose]
def setBits? : ℕ → List ℕ → Option ℕ
  | m, [] => some m
  | m, p :: l => if m.testBit p then none else setBits? (m ||| 1 <<< p) l

@[simp]
theorem setBits?_nil (m : ℕ) : m.setBits? [] = some m := by
  rw [setBits?]

@[simp]
theorem setBits?_cons (m p : ℕ) (l : List ℕ) :
    m.setBits? (p :: l) = if m.testBit p then none else (m ||| 1 <<< p).setBits? l := by
  rw [setBits?]

/-- `Nat.setBits?` succeeds exactly when the list has no repeated entry and names no bit of the
initial mask, and its value is then the inclusive-or of the initial mask and the named bits. -/
theorem setBits?_eq_some_iff {m m' : ℕ} {l : List ℕ} :
    m.setBits? l = some m' ↔ l.Nodup ∧ (∀ p ∈ l, m.testBit p = false) ∧
      m' = l.foldl (fun acc p ↦ acc ||| 1 <<< p) m := by
  induction l generalizing m with
  | nil => simpa using eq_comm
  | cons q l ih =>
    have hbit (p : ℕ) : (m ||| 1 <<< q).testBit p = false ↔ m.testBit p = false ∧ q ≠ p := by
      simp [testBit_or, one_shiftLeft, testBit_two_pow]
    rw [setBits?_cons]
    by_cases hq : m.testBit q
    · simp [hq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, ih, hbit, List.nodup_cons, List.mem_cons,
        List.foldl_cons, forall_eq_or_imp]
      grind

/-- If `Nat.setBits?` succeeds, a bit of its value is set exactly when it is set in the initial
mask or named by the list. -/
theorem testBit_of_setBits?_eq_some {m m' : ℕ} {l : List ℕ} (h : m.setBits? l = some m')
    (p : ℕ) : m'.testBit p = (m.testBit p || decide (p ∈ l)) := by
  rw [(setBits?_eq_some_iff.mp h).2.2, testBit_foldl_or]
  simp [one_shiftLeft, testBit_two_pow, List.any_eq]

/-! ### Bit tests evaluated by the kernel -/

/-- Bit `p` of `m`, read by a shift and a mask applied without notation, is `m.testBit p` as a
natural number. The kernel evaluates the left-hand side in fewer reduction steps than
`Nat.testBit`, which makes it the form to use in terms the kernel evaluates. -/
theorem land_one_shiftRight (m p : ℕ) :
    Nat.land 1 (Nat.shiftRight m p) = (m.testBit p).toNat := by
  rw [Nat.land_eq, Nat.shiftRight_eq', toNat_testBit, one_and_eq_mod_two, shiftRight_eq_div_pow]

/-- Bit `p` of `m`, read by a shift and a mask applied without notation, is zero exactly when
`m.testBit p` is false. -/
theorem beq_land_one_shiftRight_zero (m p : ℕ) :
    Nat.beq (Nat.land 1 (Nat.shiftRight m p)) 0 = !m.testBit p := by
  rw [land_one_shiftRight]
  cases m.testBit p <;> rfl

/-- A bit of an inclusive-or accumulated over the numbers below `n` by `Nat.rec` is set exactly
when it is set in the initial value or in one of the terms. This is `Nat.testBit_foldl_or` for
the form of the accumulation that costs the kernel the fewest reduction steps. -/
theorem testBit_rec_lor (f : ℕ → ℕ) (a n m : ℕ) :
    (Nat.rec (motive := fun _ ↦ ℕ) a (fun j acc ↦ Nat.lor acc (f j)) n).testBit m = true ↔
      a.testBit m = true ∨ ∃ j < n, (f j).testBit m = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- unfold one step of the recursion
    change (Nat.lor _ (f n)).testBit m = true ↔ _
    rw [Nat.lor_eq, testBit_or, Bool.or_eq_true, ih, Nat.exists_lt_succ_right, or_assoc]

/-- A bit of a conjunction accumulated over the numbers below `n` by `Nat.rec` is set exactly
when it is set in the initial value and in every term. With the terms `Nat.shiftRight m (g j)`
and the initial value `1`, bit `0` of the result tells whether the bits `g 0, …, g (n - 1)` of
`m` are all set. -/
theorem testBit_rec_land (f : ℕ → ℕ) (a n m : ℕ) :
    (Nat.rec (motive := fun _ ↦ ℕ) a (fun j acc ↦ Nat.land acc (f j)) n).testBit m = true ↔
      a.testBit m = true ∧ ∀ j < n, (f j).testBit m = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- unfold one step of the recursion
    change (Nat.land _ (f n)).testBit m = true ↔ _
    rw [Nat.land_eq, testBit_and, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_assoc]

end Nat
