/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Set.Subsingleton

/-!
# Sums of exponents with two values

If every sum `d + e` with `d ∈ D` and `e ∈ E` of finitely supported functions `σ →₀ ℕ` takes one
of two values `a` and `b`, then `D` or `E` has at most one element
(`Finsupp.subsingleton_or_subsingleton_of_forall_add_eq_or_eq`). With two distinct points in each
set, the four sums `d + e`, `d + e'`, `d' + e`, `d' + e'` cannot take only two values, because
`d + e = d' + e'` and `d + e' = d' + e` give `2 d = 2 d'`.

This is the lattice step of the segment criterion for the irreducibility of a multivariate
polynomial whose Newton polytope is a segment without interior lattice points.

## Main statements

* `Finsupp.subsingleton_or_subsingleton_of_forall_add_eq_or_eq`: if `D + E ⊆ {a, b}`, then `D`
  or `E` is a subsingleton.
-/

public section

namespace Finsupp

/-- If every sum `d + e` with `d ∈ D` and `e ∈ E` is `a` or `b`, then `D` or `E` has at most one
element. -/
theorem subsingleton_or_subsingleton_of_forall_add_eq_or_eq {σ : Type*} {D E : Set (σ →₀ ℕ)}
    {a b : σ →₀ ℕ} (h : ∀ d ∈ D, ∀ e ∈ E, d + e = a ∨ d + e = b) :
    D.Subsingleton ∨ E.Subsingleton := by
  refine or_iff_not_imp_left.2 fun hD e he e' he' ↦ by_contra fun hee ↦ ?_
  obtain ⟨d, hd, d', hd', hdd⟩ := Set.not_subsingleton_iff.1 hD
  obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hdd (Finsupp.ext h)
  obtain ⟨j, hj⟩ := not_forall.1 fun h ↦ hee (Finsupp.ext h)
  -- Compare the four sums `d + e`, `d + e'`, `d' + e`, `d' + e'` at the coordinates `i` and `j`.
  have key : ∀ x ∈ D, ∀ y ∈ E, (x i + y i = a i ∧ x j + y j = a j) ∨
      (x i + y i = b i ∧ x j + y j = b j) := by
    intro x hx y hy
    rcases h x hx y hy with rfl | rfl <;> simp
  rcases key d hd e he with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
    rcases key d hd e' he' with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
    rcases key d' hd' e he with ⟨h₃, h₃'⟩ | ⟨h₃, h₃'⟩ <;>
    rcases key d' hd' e' he' with ⟨-, h₄'⟩ | ⟨-, h₄'⟩ <;>
    omega

end Finsupp
