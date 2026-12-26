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
The lists of length `1` which satisfy `P` correspond to the elements `a` such that `P [a]`
(`List.singletonEquiv`).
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

/-- Lists of length `1` are elements: the elements `a` such that `P [a]` correspond to the lists of
length `1` which satisfy `P`, by sending `a` to `[a]`. -/
def singletonEquiv (P : List α → Prop) :
    {a : α // P [a]} ≃ {l : List α // l.length = 1 ∧ P l} where
  toFun a := ⟨[a.val], rfl, a.property⟩
  invFun l := ⟨l.val.head (ne_nil_of_length_eq_add_one l.property.1), by
    obtain ⟨l, hlen, hl⟩ := l
    obtain ⟨a, rfl⟩ := length_eq_one_iff.1 hlen
    exact hl⟩
  left_inv _ := rfl
  right_inv l := by
    obtain ⟨l, hlen, hl⟩ := l
    obtain ⟨a, rfl⟩ := length_eq_one_iff.1 hlen
    rfl

/-- The list of length `1` attached to the element `a` is `[a]`. -/
@[simp]
theorem singletonEquiv_apply_coe (P : List α → Prop) (a : {a : α // P [a]}) :
    (singletonEquiv P a).val = [a.val] := (rfl)

/-- The element attached to a list of length `1` is the only entry of the list. -/
@[simp]
theorem singleton_singletonEquiv_symm_apply (P : List α → Prop)
    (l : {l : List α // l.length = 1 ∧ P l}) :
    [((singletonEquiv P).symm l).val] = l.val := by
  rw [← singletonEquiv_apply_coe, Equiv.apply_symm_apply]

end List
