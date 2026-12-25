/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Vector.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Vectors and lists of a given length

A vector of length `n + 1` has underlying list `a :: l` exactly when its head is `a` and the
underlying list of its tail is `l` (`List.Vector.toList_eq_cons_iff`).

For lists of a given length, written as a subtype, there is one list of length `0`
(`List.nilEquiv`), and a list of length `n + 1` is its head and its tail (`List.consEquiv`).
-/

public section

namespace List.Vector

variable {α : Type*} {n : ℕ}

/-- The underlying list of a nonempty vector is `a :: l` iff its head is `a` and its tail has
underlying list `l`. -/
theorem toList_eq_cons_iff {v : List.Vector α (n + 1)} {a : α} {l : List α} :
    v.toList = a :: l ↔ v.head = a ∧ v.tail.toList = l := by
  conv_lhs => rw [← cons_head_tail v, toList_cons]
  exact List.cons_eq_cons

end List.Vector

namespace List

variable (α : Type*) (n : ℕ)

/-- There is one list of length `0`. -/
def nilEquiv : Unit ≃ {l : List α // l.length = 0} where
  toFun _ := Vector.nil
  invFun _ := ()
  left_inv _ := rfl
  right_inv l := (Vector.eq_nil l).symm

@[simp]
theorem nilEquiv_apply (x : Unit) : nilEquiv α x = ⟨[], length_nil⟩ := (rfl)

/-- A list of length `n + 1` is its head and its tail, a list of length `n`. -/
def consEquiv : α × {l : List α // l.length = n} ≃ {l : List α // l.length = n + 1} where
  toFun x := Vector.cons x.1 x.2
  invFun l := (Vector.head l, Vector.tail l)
  left_inv x := Prod.ext (Vector.head_cons x.1 x.2) (Vector.tail_cons x.1 x.2)
  right_inv := Vector.cons_head_tail

variable {α n}

@[simp]
theorem consEquiv_apply (x : α × {l : List α // l.length = n}) :
    consEquiv α n x = ⟨x.1 :: x.2.val, by simp [x.2.property]⟩ := (rfl)

@[simp]
theorem consEquiv_symm_cons (a : α) (l : List α) (h : (a :: l).length = n + 1) :
    (consEquiv α n).symm ⟨a :: l, h⟩ = (a, ⟨l, by simpa using h⟩) := (rfl)

end List
