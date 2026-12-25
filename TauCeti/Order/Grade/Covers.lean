/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade

import Mathlib.Order.Atoms

/-!
# Monotonicity along covers in a graded order

In an `ℕ`-graded partial order any two comparable elements are joined by a finite sequence of
covers, as many as the difference of their grades. So a function is monotone as soon as it is
monotone along covers, and a bound on its growth along single covers gives a bound on its growth
between comparable elements. The latter turns the local conditions defining semimodular lattices
into inequalities for the grade.

Mathlib's `le_iff_reflTransGen_covBy` and `monotone_iff_forall_covBy` are the first two statements
for locally finite orders. An `ℕ`-graded order need not be locally finite.

## Main results

* `TauCeti.reflTransGen_covBy_of_le`: in an `ℕ`-graded partial order, comparable elements are
  joined by a finite sequence of covers.
* `TauCeti.monotone_of_forall_covBy`: in an `ℕ`-graded partial order, a function that is monotone
  along covers is monotone.
* `TauCeti.apply_add_grade_le_of_forall_covBy`: a function to `ℕ` that increases by at most one
  along every cover increases between `a ≤ b` by at most the difference of their grades.
-/

public section

namespace TauCeti

variable {α : Type*} [PartialOrder α] [GradeOrder ℕ α]

/-- In an `ℕ`-graded partial order, if `a ≤ b` then a finite sequence of covers leads from `a` to
`b`. -/
theorem reflTransGen_covBy_of_le {a b : α} (hab : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  induction h : grade ℕ b - grade ℕ a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    obtain rfl | hlt := hab.eq_or_lt
    · exact .refl
    obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt hlt
    have := hac.grade_eq_add_one
    have := grade_mono (𝕆 := ℕ) hcb
    exact .head hac (ih _ (by omega) hcb rfl)

/-- In an `ℕ`-graded partial order, a function that is monotone along covers is monotone. -/
theorem monotone_of_forall_covBy {β : Type*} [Preorder β] {f : α → β}
    (hf : ∀ ⦃x y⦄, x ⋖ y → f x ≤ f y) : Monotone f := by
  intro a b hab
  simpa [Relation.reflTransGen_eq_self] using
    Relation.ReflTransGen.lift f (fun _ _ h ↦ hf h) a b (reflTransGen_covBy_of_le hab)

/-- In an `ℕ`-graded partial order, a function to `ℕ` that increases by at most one along every
cover increases between `a ≤ b` by at most the difference of their grades. -/
theorem apply_add_grade_le_of_forall_covBy {f : α → ℕ}
    (hf : ∀ ⦃x y⦄, x ⋖ y → f y ≤ f x + 1) {a b : α} (hab : a ≤ b) :
    f b + grade ℕ a ≤ f a + grade ℕ b := by
  have hmono : Monotone fun x ↦ (grade ℕ x : ℤ) - f x := monotone_of_forall_covBy fun x y h ↦ by
    have := h.grade_eq_add_one
    have := hf h
    omega
  have := hmono hab
  dsimp only at this
  omega

end TauCeti
