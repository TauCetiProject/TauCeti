/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.Interval.Finset.Basic

/-!
# Cancellation in incidence algebras

An incidence function with left regular diagonal entries can be cancelled on the left.
Local finiteness suffices even for an infinite partially ordered set.
-/

public section

open Finset

namespace IncidenceAlgebra

variable {R α : Type*} [AddCommMonoid R] [IsCancelAdd R] [Mul R]
  [PartialOrder α] [LocallyFiniteOrder α]

/-- Left convolution by `f` is injective if left multiplication by each `f x x` is injective. -/
theorem isLeftRegular_of_forall_isLeftRegular (f : IncidenceAlgebra R α)
    (hf : ∀ x, IsLeftRegular (f x x)) : IsLeftRegular f := by
  intro g h he
  ext a b hab
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    have heq := congrArg (fun p : IncidenceAlgebra R α ↦ p a b) he
    simp only [mul_apply, Icc_eq_cons_Ioc hab, sum_cons] at heq
    have htail : ∑ x ∈ Ioc a b, f a x * g x b = ∑ x ∈ Ioc a b, f a x * h x b := by
      refine sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hax, hxb⟩ := mem_Ioc.mp hx
      have hlt := card_Icc_lt_card_Icc_left hab hax (le_refl b)
      rw [hn] at hlt
      rw [ih _ hlt x hxb rfl]
    rw [htail] at heq
    exact hf a (add_right_cancel heq)

end IncidenceAlgebra
