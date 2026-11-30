/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Finite sums bounded through majorants

`Finset.sum_le_mul_sum_of_forall_exists_le_mul` bounds a finite sum in an ordered ring, each
term of which is dominated by a product `m x * b a`, using a uniform bound on the partial sums of
the majorant `m`. `Fintype.sum_ite_nonneg_le_of_injective` bounds the nonnegative part of a
majorant in an ordered additive monoid along an injective family of points satisfying a predicate
by a bound on its sums over finite sets of such points. Both are the counting steps of the
large-sieve tower estimates.
-/

public section

/-- If every term `g x`, `x ∈ S`, is at most `m x * b a` for some index `a`, and every
partial sum of `m` over a subset of `S` is at most `δ`, then `∑ x ∈ S, g x ≤ δ * ∑ a, b a`.
The terms `g x` may have any sign: those with `m x < 0` are nonpositive and are dropped. -/
theorem Finset.sum_le_mul_sum_of_forall_exists_le_mul {A B R : Type*} [Fintype B]
    [CommSemiring R] [LinearOrder R] [IsOrderedRing R] (S : Finset A)
    (g m : A → R) (b : B → R) (δ : R) (hb : ∀ a, 0 ≤ b a)
    (h : ∀ x ∈ S, ∃ a, g x ≤ m x * b a)
    (hδ : ∀ T ⊆ S, ∑ x ∈ T, m x ≤ δ) :
    ∑ x ∈ S, g x ≤ δ * ∑ a, b a := by
  classical
  let T := S.filter (fun x => 0 ≤ m x)
  have ht : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∑ x ∈ T, g x := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x => 0 ≤ m x)]
      refine add_le_of_nonpos_right (Finset.sum_nonpos fun x hx => ?_)
      obtain ⟨hxS, hm⟩ := Finset.mem_filter.mp hx
      obtain ⟨a, ha⟩ := h x hxS
      exact ha.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm) (hb a))
    _ ≤ ∑ x ∈ T, m x * ∑ a, b a := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨a, ha⟩ := h x (ht hx)
      exact ha.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun a _ => hb a) (Finset.mem_univ a))
        (Finset.mem_filter.mp hx).2)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hδ T ht) (Finset.sum_nonneg fun a _ => hb a)

/-- The nonnegative values of `m` at the points `d a` satisfying `p`, for injective `d`, sum to
at most any bound on the sums of `m` over finite sets of points satisfying `p`. -/
theorem Fintype.sum_ite_nonneg_le_of_injective {A X M : Type*} [Fintype A]
    [AddCommMonoid M] [LinearOrder M] (d : A → X) (hd : Function.Injective d)
    (p : X → Prop) [DecidablePred p] (m : X → M) (B : M)
    (hB : ∀ S : Finset X, (∀ x ∈ S, p x) → ∑ x ∈ S, m x ≤ B) :
    (∑ a, if p (d a) ∧ 0 ≤ m (d a) then m (d a) else 0) ≤ B := by
  classical
  let T := Finset.univ.filter (fun a => p (d a) ∧ 0 ≤ m (d a))
  have hT : ∀ x ∈ T.image d, p x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2.1
  rw [← Finset.sum_filter, ← Finset.sum_image hd.injOn]
  exact hB (T.image d) hT
