/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Basic

/-!
# Ordered pairs as pairs above the diagonal, pairs below it and the diagonal

For a linear order `α`, every pair `(a, b)` in `α × α` lies either above the diagonal (`a < b`),
below it (`b < a`), or on it (`a = b`). Naming a pair below the diagonal by its transpose, which
lies above it, gives the equivalence `Equiv.prodEquivStrictUpperSum α` of `α × α` with two copies of
the pairs above the diagonal and a copy of `α`. For `α = Fin n` the pairs above the diagonal are
`TauCeti.FinStrictUpper n`, the strict upper positions of a square matrix.

## Main definitions

* `Equiv.prodEquivStrictUpperSum α`: `α × α` as the pairs `ab` with `ab.1 < ab.2`, the transposes
  of such pairs, and the diagonal.
-/

public section

namespace Equiv

variable (α : Type*) [LinearOrder α]

/-- The pairs `(a, b)` of a linear order `α` as the pairs above the diagonal, the pairs below it
(each given by its transpose, which lies above the diagonal) and the diagonal. -/
def prodEquivStrictUpperSum :
    α × α ≃ ({ab : α × α // ab.1 < ab.2} ⊕ {ab : α × α // ab.1 < ab.2}) ⊕ α where
  toFun ab :=
    if h : ab.1 < ab.2 then .inl (.inl ⟨ab, h⟩)
    else if h' : ab.2 < ab.1 then .inl (.inr ⟨ab.swap, h'⟩) else .inr ab.1
  invFun := Sum.elim (Sum.elim Subtype.val fun ab ↦ ab.val.swap) fun a ↦ (a, a)
  left_inv := by
    rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h]
    · simp
    · simp [h, h.not_gt]
  right_inv := by
    rintro ((⟨ab, h⟩ | ⟨ab, h⟩) | a)
    · simp [h]
    · simp [h, h.not_gt]
    · simp

variable {α}

/-- A pair above the diagonal is sent to itself, in the first copy of the pairs above it. -/
@[simp]
theorem prodEquivStrictUpperSum_apply_of_lt {a b : α} (h : a < b) :
    prodEquivStrictUpperSum α (a, b) = .inl (.inl ⟨(a, b), h⟩) := by
  simp [prodEquivStrictUpperSum, h]

/-- A pair below the diagonal is sent to its transpose, in the second copy of the pairs above it. -/
@[simp]
theorem prodEquivStrictUpperSum_apply_of_gt {a b : α} (h : b < a) :
    prodEquivStrictUpperSum α (a, b) = .inl (.inr ⟨(b, a), h⟩) := by
  simp [prodEquivStrictUpperSum, h, h.not_gt]

/-- A pair `(a, a)` on the diagonal is sent to `a`. -/
@[simp]
theorem prodEquivStrictUpperSum_apply_self (a : α) :
    prodEquivStrictUpperSum α (a, a) = .inr a := by
  simp [prodEquivStrictUpperSum]

@[simp]
theorem prodEquivStrictUpperSum_symm_apply_inl_inl (ab : {ab : α × α // ab.1 < ab.2}) :
    (prodEquivStrictUpperSum α).symm (.inl (.inl ab)) = ab.val :=
  (rfl)

@[simp]
theorem prodEquivStrictUpperSum_symm_apply_inl_inr (ab : {ab : α × α // ab.1 < ab.2}) :
    (prodEquivStrictUpperSum α).symm (.inl (.inr ab)) = ab.val.swap :=
  (rfl)

@[simp]
theorem prodEquivStrictUpperSum_symm_apply_inr (a : α) :
    (prodEquivStrictUpperSum α).symm (.inr a) = (a, a) :=
  (rfl)

end Equiv
