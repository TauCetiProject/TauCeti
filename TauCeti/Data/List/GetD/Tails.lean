/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD

/-!
# Reading an entry of a list as the head of one of its tails

`l.getDTails i d` is the entry `i` of the list `l`, or `d` beyond its end, as `List.getD`
(`List.getDTails_eq_getD`). It is written for evaluation by the kernel, in a computation that reads
the same list many times. `List.getD` walks along the list from its front at every reading.
`List.getDTails` takes the head of the `i`-th tail of `l`, and the kernel uses a tail again that it
has computed before, if `l` is the same expression and `i` is a numeral. According to the kernel's
diagnostics (Lean 4.38.0-rc2), reading each entry of a list of `128` numerals once, and reading each
entry `16` times, both unfold `List.tail` `253` times. If `i` is not yet a numeral, as in
`l.getDTails (p / 16) d`, every reading computes the last of its tails again; `Nat.force` turns `i`
into a numeral.

The recursion of the kernel is as deep as `i`: it reads the last entry of a list of `3000` entries,
but not of one of `10000`.

Lean has a data type for readings by the kernel, the decision tree `Lean.RArray`. Its function
`Lean.RArray.ofFn` does not reduce in the kernel, so it would need another function that builds the
tree. In two of the order proofs that use `List.getDTails` such a tree took the same time. A list
can also be read while it still grows, as in the computation of rows by a walk.
-/

public section

namespace List

variable {α : Type*}

/-- The entry `i` of the list `l`, or `d` beyond its end, as the head of the list that is left when
the head of `l` is removed `i` times: `List.getD` in a form for evaluation by the kernel
(`List.getDTails_eq_getD`). The body is exposed so that the kernel can evaluate the entry in
importing modules. -/
@[expose]
def getDTails (l : List α) (i : ℕ) (d : α) : α :=
  headD (Nat.rec (motive := fun _ ↦ List α) l (fun _ t ↦ t.tail) i) d

/-- The list that is left when the head is removed `i` times is `l.drop i`. -/
private theorem rec_tail_eq_drop (l : List α) (i : ℕ) :
    Nat.rec (motive := fun _ ↦ List α) l (fun _ t ↦ t.tail) i = l.drop i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [ih, tail_drop]

/-- `List.getDTails` is `List.getD`. -/
@[simp]
theorem getDTails_eq_getD (l : List α) (i : ℕ) (d : α) : l.getDTails i d = l.getD i d := by
  rw [getDTails, rec_tail_eq_drop, headD_eq_head?_getD, head?_drop, getD_eq_getElem?_getD]

end List
