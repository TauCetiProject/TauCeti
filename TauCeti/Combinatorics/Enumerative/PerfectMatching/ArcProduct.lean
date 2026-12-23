/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weight
import TauCeti.Algebra.BigOperators.Finset.Involution

/-!
# Products over the arcs of a perfect matching

A perfect matching of a linearly ordered type has its arcs indexed by their smaller ends. A function
on the points is the same as a choice, for each arc, of a pair of values
(`TauCeti.PerfectMatching.bijective_apply_arcs`), and a product over the points is a product over
the arcs (`TauCeti.PerfectMatching.prod_eq_prod_arcs`). There are half as many arcs as points
(`TauCeti.PerfectMatching.card_arcs`). In terms of the weight of a matching: if the
weight of a pair is the product of the weights of its two points, the weight of the matching is the
product over all points (`TauCeti.PerfectMatching.weight_apply_mul_apply`).
-/

public section

namespace TauCeti.PerfectMatching

open Finset

/-- A function on the points of a perfect matching is the same as a choice, for each arc, of the
pair of its values at the smaller and at the larger end. -/
theorem bijective_apply_arcs {β γ : Type*} [LinearOrder β] (D : PerfectMatching β) :
    Function.Bijective fun (t : β → γ) (x : {x // x < D.val x}) ↦ (t x, t (D.val x)) := by
  refine ⟨fun t t' h ↦ funext fun x ↦ ?_, fun f ↦ ?_⟩
  · rcases lt_or_gt_of_ne (D.apply_ne x) with hx | hx
    · have := congrArg Prod.snd (congrFun h ⟨D.val x, by rwa [D.apply_apply]⟩)
      simpa only [D.apply_apply] using this
    · exact congrArg Prod.fst (congrFun h ⟨x, hx⟩)
  · refine ⟨fun x ↦ if h : x < D.val x then (f ⟨x, h⟩).1 else
      (f ⟨D.val x, by rw [D.apply_apply]; exact (not_lt.1 h).lt_of_ne (D.apply_ne x)⟩).2, ?_⟩
    funext ⟨x, hx⟩
    simp [hx, D.apply_apply, hx.not_gt]

variable {α R : Type*} [Fintype α] [LinearOrder α]

/-- A perfect matching has half as many arcs as points. -/
theorem card_arcs (D : PerfectMatching α) :
    Fintype.card {x // x < D.val x} = Fintype.card α / 2 := by
  -- Read the weight with one factor for each arc in the multiplicative monoid of `ℕ`.
  have h := D.weight_const (Multiplicative.ofAdd 1)
  rw [weight_def, ← prod_filter, prod_const, ← Fintype.card_subtype] at h
  simpa [← ofAdd_nsmul] using h

variable [CommMonoid R]

/-- If the weight of a pair is the product of the weights of its two points, the weight of a
perfect matching is the product of the weights of all points. -/
@[simp]
theorem weight_apply_mul_apply (D : PerfectMatching α) (f : α → R) :
    D.weight (fun x y ↦ f x * f y) = ∏ x, f x := by
  rw [weight_def]
  refine prod_eq_prod_of_involution univ D.val (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ D.apply_apply x) (fun x _ hx ↦ absurd hx (D.apply_ne x)) fun x _ hx ↦ ?_
  rcases lt_or_gt_of_ne hx with hx | hx <;> simp [D.apply_apply, hx, hx.not_gt, mul_comm]

/-- A product over the points is a product over the arcs, each arc contributing the factors at its
smaller and at its larger end. -/
theorem prod_eq_prod_arcs (D : PerfectMatching α) (f : α → R) :
    ∏ x, f x = ∏ x : {x // x < D.val x}, f x * f (D.val x) := by
  rw [← D.weight_apply_mul_apply f, weight_def, ← prod_filter]
  exact prod_subtype _ (fun x ↦ by simp) _

end TauCeti.PerfectMatching
