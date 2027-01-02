/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Even
import TauCeti.Data.Fin.Rev

/-!
# Products over `Fin n` and reversal

A tuple `z` in a commutative group has the form `z i = x i * x i.rev` if and only if it is invariant
under the reversal `Fin.rev` and its product is a square. The condition on the product is a
condition on the middle entry, so it is automatic for tuples of even length.

## Main results

* `Fin.exists_mul_rev_eq_iff`: the characterization of the tuples `i ↦ x i * x i.rev`.
-/

public section

namespace Fin

/-- A tuple `z` in a commutative group has the form `z i = x i * x i.rev` if and only if it is
invariant under reversal and its product is a square. -/
@[to_additive /-- A tuple `z` in a commutative additive group has the form `z i = x i + x i.rev` if
and only if it is invariant under reversal and its sum is twice an element. -/]
theorem exists_mul_rev_eq_iff {n : ℕ} {G : Type*} [CommGroup G] {z : Fin n → G} :
    (∃ x : Fin n → G, ∀ i, x i * x i.rev = z i) ↔
      (∀ i, z i.rev = z i) ∧ IsSquare (∏ i, z i) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i ↦ by rw [← hx, ← hx, Fin.rev_rev, mul_comm], ∏ i, x i, ?_⟩
    simp_rw [← hx, Finset.prod_mul_distrib]
    exact congrArg _ (Equiv.prod_comp Fin.revPerm x)
  · rintro ⟨hz, hsq⟩
    let y (i : Fin n) : G := if i < i.rev then z i else 1
    have hy (i : Fin n) (hi : i.rev ≠ i) : y i * y i.rev = z i := by
      rcases lt_or_gt_of_ne hi with h | h
      · simp [y, h, h.not_gt, hz]
      · simp [y, h, h.not_gt]
    by_cases hm : ∃ m : Fin n, m.rev = m
    · obtain ⟨m, hm⟩ := hm
      have hne (i : Fin n) (hi : i ≠ m) : i.rev ≠ i := fun h ↦
        hi (Fin.eq_of_eq_rev_of_eq_rev h.symm hm.symm)
      have hprod : ∏ i, z i / (y i * y i.rev) = z m := by
        rw [Fintype.prod_eq_single m fun i hi ↦ by rw [hy i (hne i hi), div_self']]
        simp [y, hm]
      obtain ⟨w, hw⟩ : IsSquare (z m) := by
        rw [← hprod, Finset.prod_div_distrib, Finset.prod_mul_distrib]
        exact hsq.div ⟨_, congrArg _ (Equiv.prod_comp Fin.revPerm y)⟩
      refine ⟨Function.update y m w, fun i ↦ ?_⟩
      obtain rfl | hi := eq_or_ne i m
      · rw [hm, Function.update_self, hw]
      · rw [Function.update_of_ne hi, Function.update_of_ne fun h ↦ hi (by
          rw [← Fin.rev_rev i, h, hm]), hy i (hne i hi)]
    · push Not at hm
      exact ⟨y, fun i ↦ hy i (hm i)⟩

end Fin
