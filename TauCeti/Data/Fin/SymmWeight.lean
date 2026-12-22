/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic

/-!
# Symmetric weights on `Fin m` from an upper-triangular specification

A symmetric function on `Fin m × Fin m` with zero diagonal is determined by its values at pairs
`i < j`. `TauCeti.symmFinWeight f` builds such a function from a specification `f : ℕ → ℕ → α`
read at the index values `f i j` for `i < j`. This is convenient for families of weighted graphs
on `Fin m` described by formulas in the indices, such as the affine Dynkin trees.

## Main definitions

* `TauCeti.symmFinWeight f`: the symmetric function on `Fin m` with zero diagonal whose value at
  `i < j` is `f i j`.

## Main results

* `TauCeti.symmFinWeight_def`: the defining case split of `symmFinWeight f`.
* `TauCeti.symmFinWeight_symm`: `symmFinWeight f` is symmetric.
* `TauCeti.symmFinWeight_self`: `symmFinWeight f` vanishes on the diagonal.
* `TauCeti.symmFinWeight_of_lt`: `symmFinWeight f i j = f i j` when `i < j`.
-/

public section

namespace TauCeti

variable {α : Type*} [Zero α] {m : ℕ}

/-- The symmetric function on `Fin m` with zero diagonal determined by its upper-triangular values:
at `i < j` it is `f i j`, at `j < i` it is `f j i`, and on the diagonal it is `0`. -/
def symmFinWeight (f : ℕ → ℕ → α) (i j : Fin m) : α :=
  if i.val < j.val then f i.val j.val
  else if j.val < i.val then f j.val i.val
  else 0

/-- Unfolding `symmFinWeight f`: it is `f i j` above the diagonal, `f j i` below it, and `0` on
the diagonal. -/
theorem symmFinWeight_def (f : ℕ → ℕ → α) (i j : Fin m) :
    symmFinWeight f i j =
      if i.val < j.val then f i.val j.val
      else if j.val < i.val then f j.val i.val
      else 0 :=
  (rfl)

/-- `symmFinWeight f` is symmetric. -/
theorem symmFinWeight_symm (f : ℕ → ℕ → α) (i j : Fin m) :
    symmFinWeight f j i = symmFinWeight f i j := by
  dsimp [symmFinWeight]
  split_ifs <;> first | rfl | omega

/-- `symmFinWeight f` vanishes on the diagonal. -/
@[simp]
theorem symmFinWeight_self (f : ℕ → ℕ → α) (i : Fin m) : symmFinWeight f i i = 0 := by
  simp [symmFinWeight]

/-- Above the diagonal, `symmFinWeight f` is the specification `f`. -/
theorem symmFinWeight_of_lt (f : ℕ → ℕ → α) {i j : Fin m} (h : i.val < j.val) :
    symmFinWeight f i j = f i.val j.val := by
  simp [symmFinWeight, h]

end TauCeti
