/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Order.Grade

/-!
# Boolean intervals of graded orders

Let `[a, b]` be an interval of an `ℕ`-graded order that is isomorphic to the lattice of finite
subsets of a type. The grade of an element of `[a, b]` is then the grade of `a` plus the cardinality
of the corresponding subset (`OrderIso.grade_eq_add_card_apply`), so the binomial theorem can be
written as a sum over `[a, b]`.

## Main results

* `OrderIso.sum_Icc_pow_mul_pow_eq_add_pow`: the binomial theorem over `[a, b]`, for two commuting
  elements of a semiring.
-/

public section

open Finset

namespace OrderIso

variable {α P : Type*} [Preorder P] [GradeOrder ℕ P] {a b : P}

/-- The binomial theorem over an interval `[a, b]` of an `ℕ`-graded preorder that is isomorphic to
the lattice of finite subsets of a type, for commuting elements `x` and `y` of a semiring:
`∑_{a ≤ s ≤ b} x^(grade s - grade a) * y^(grade b - grade s) = (x + y)^(grade b - grade a)`. -/
theorem sum_Icc_pow_mul_pow_eq_add_pow {R : Type*} [Semiring R] [LocallyFiniteOrder P]
    (e : Set.Icc a b ≃o Finset α) {x y : R} (h : Commute x y) :
    ∑ s ∈ Icc a b, x ^ (grade ℕ s - grade ℕ a) * y ^ (grade ℕ b - grade ℕ s) =
      (x + y) ^ (grade ℕ b - grade ℕ a) := by
  have : Finite (Finset α) := .of_equiv _ e.toEquiv
  have : Finite α := .of_injective _ (singleton_injective (α := α))
  have := Fintype.ofFinite α
  -- The binomial theorem, as a sum over all subsets of `α`.
  have hsum : (x + y) ^ Fintype.card α =
      ∑ A : Finset α, x ^ #A * y ^ (Fintype.card α - #A) := by
    rw [← powerset_univ, sum_powerset_apply_card fun m => x ^ m * y ^ (Fintype.card α - m),
      card_univ, h.add_pow]
    exact sum_congr rfl fun m _ => by rw [nsmul_eq_mul, Nat.cast_comm]
  rw [e.grade_eq_add_card, Nat.add_sub_cancel_left, hsum]
  refine sum_bij' (fun s hs => e ⟨s, mem_Icc.1 hs⟩) (fun A _ => (e.symm A : P))
    (fun _ _ => mem_univ _) (fun A _ => mem_Icc.2 (e.symm A).property) (by simp) (by simp)
    fun s hs => ?_
  rw [e.grade_eq_add_card_apply ⟨s, mem_Icc.1 hs⟩, Nat.add_sub_cancel_left, Nat.add_sub_add_left]

end OrderIso
