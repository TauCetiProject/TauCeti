/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Grade
import TauCeti.Order.Grade

/-!
# Boolean intervals of graded orders

Let `[a, b]` be an interval of an `ℕ`-graded order that is isomorphic to the lattice of finite
subsets of a type. The grade of an element of `[a, b]` is then the grade of `a` plus the cardinality
of the corresponding subset, so the binomial theorem can be written as a sum over `[a, b]`.

## Main results

* `OrderIso.grade_eq_add_card_apply`: the grade of an element of `[a, b]` in terms of the
  corresponding subset.
* `OrderIso.sum_Icc_pow_mul_pow_eq_add_pow`: the binomial theorem over `[a, b]`.
-/

public section

open Finset

namespace OrderIso

variable {α P : Type*} [Preorder P] [GradeOrder ℕ P] {a b : P}

/-- If an interval `[a, b]` of an `ℕ`-graded preorder is isomorphic to the lattice of finite subsets
of `α`, then the grade of an element of `[a, b]` is the grade of `a` plus the cardinality of the
corresponding subset. -/
theorem grade_eq_add_card_apply (e : Set.Icc a b ≃o Finset α) (s : Set.Icc a b) :
    grade ℕ (s : P) = grade ℕ a + #(e s) := by
  classical
  obtain ⟨A, rfl⟩ := e.symm.surjective s
  rw [e.apply_symm_apply]
  induction A using Finset.induction_on with
  | empty =>
    have hab : a ≤ b := (e.symm ∅).property.1.trans (e.symm ∅).property.2
    have h : e ⟨a, le_rfl, hab⟩ = ∅ := e.map_bot' (fun x => x.property.1) fun _ => bot_le
    simp [← h]
  | insert i A hi ih =>
    have hcov : (e.symm A : P) ⋖ e.symm (insert i A) :=
      ((apply_covBy_apply_iff e.symm).2 (covBy_insert hi)).image (OrderEmbedding.subtype _)
        (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)
    rw [hcov.grade_eq_add_one, ih, card_insert_of_notMem hi, add_assoc]

/-- The binomial theorem over an interval `[a, b]` of an `ℕ`-graded preorder that is isomorphic to
the lattice of finite subsets of a type:
`∑_{a ≤ s ≤ b} x^(grade s - grade a) * y^(grade b - grade s) = (x + y)^(grade b - grade a)`. -/
theorem sum_Icc_pow_mul_pow_eq_add_pow {R : Type*} [CommSemiring R] [LocallyFiniteOrder P]
    (e : Set.Icc a b ≃o Finset α) (x y : R) :
    ∑ s ∈ Icc a b, x ^ (grade ℕ s - grade ℕ a) * y ^ (grade ℕ b - grade ℕ s) =
      (x + y) ^ (grade ℕ b - grade ℕ a) := by
  have : Finite (Finset α) := .of_equiv _ e.toEquiv
  have : Finite α := .of_injective _ (singleton_injective (α := α))
  have := Fintype.ofFinite α
  have hab : a ≤ b := (e.symm ∅).property.1.trans (e.symm ∅).property.2
  have hb : grade ℕ b = grade ℕ a + Fintype.card α := by
    have h : e ⟨b, hab, le_rfl⟩ = univ := e.map_top' (fun x => x.property.2) fun _ => le_top
    simpa [h] using e.grade_eq_add_card_apply ⟨b, hab, le_rfl⟩
  rw [hb, Nat.add_sub_cancel_left, ← Fintype.sum_pow_mul_eq_add_pow]
  refine sum_bij' (fun s hs => e ⟨s, mem_Icc.1 hs⟩) (fun A _ => (e.symm A : P))
    (fun _ _ => mem_univ _) (fun A _ => mem_Icc.2 (e.symm A).property) (by simp) (by simp)
    fun s hs => ?_
  rw [e.grade_eq_add_card_apply ⟨s, mem_Icc.1 hs⟩, Nat.add_sub_cancel_left, Nat.add_sub_add_left]

end OrderIso
