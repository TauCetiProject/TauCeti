/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finsupp.Order
import TauCeti.Data.Finsupp.Multiset

/-!
# Induction on nonpositive integer-valued finitely supported functions

A property of `0` that is preserved by subtracting `Finsupp.single a 1` holds for every
`e : α →₀ ℤ` with `e ≤ 0`. This is `Finsupp.induction_add_single_one` for the function `-e`, whose
values are natural numbers.

## Main results

* `Finsupp.induction_sub_single_one`: the induction principle.
-/

public section

namespace Finsupp

/-- Induction on integer-valued functions `e ≤ 0` by unit steps: a property of `0` that is preserved
by subtracting `single a 1` for every `a` holds for every `e ≤ 0`. -/
@[elab_as_elim]
theorem induction_sub_single_one {α : Type*} {motive : (α →₀ ℤ) → Prop} {e : α →₀ ℤ} (he : e ≤ 0)
    (zero : motive 0) (sub_single_one : ∀ a, ∀ e ≤ 0, motive e → motive (e - single a 1)) :
    motive e := by
  have h (n : α →₀ ℕ) : -n.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero ≤ 0 ∧
      motive (-n.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
    induction n using induction_add_single_one with
    | zero => simpa using zero
    | add_single_one a n ih =>
      rw [mapRange_add Nat.cast_add, mapRange_single, Nat.cast_one, neg_add, ← sub_eq_add_neg]
      exact ⟨(sub_le_self _ (single_nonneg.2 zero_le_one)).trans ih.1, sub_single_one a _ ih.1 ih.2⟩
  have hn : e = -(e.mapRange (fun m => (-m).toNat) (by simp)).mapRange (Nat.cast : ℕ → ℤ)
      Nat.cast_zero := by
    ext a
    have ha : e a ≤ 0 := he a
    simp only [neg_apply, mapRange_apply]
    lia
  rw [hn]
  exact (h _).2

end Finsupp
