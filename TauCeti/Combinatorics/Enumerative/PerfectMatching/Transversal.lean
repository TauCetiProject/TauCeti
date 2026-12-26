/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.InvolutionTransversal
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Common transversals of two perfect matchings

Let `D` and `E` be perfect matchings of a finite type `α`. The arcs of `D` and of `E` together form
cycles along which the two matchings alternate. Such a cycle has even length, so its points can be
coloured alternately with two colours. Hence the points of `α` can be divided into two halves such
that every arc of either matching joins the two halves: the involutions `D` and `E` have a common
transversal in the sense of `TauCeti.IsInvolutionTransversal`.

The proof uses the permutation `D * E`. It splits each alternating cycle into two cycles, exchanged
by `D` and by `E`, and a common transversal chooses one of the two.

## Main results

* `TauCeti.PerfectMatching.exists_isInvolutionTransversal_pair`: two perfect matchings have a common
  transversal.
-/

public section

open Equiv.Perm Finset

namespace TauCeti.PerfectMatching

/-- **Two perfect matchings have a common transversal**: the points can be divided into two halves
such that every arc of either matching joins the two halves. -/
theorem exists_isInvolutionTransversal_pair {α : Type*} [Fintype α] (D E : PerfectMatching α) :
    ∃ T : Finset α, IsInvolutionTransversal D.val univ T ∧
      IsInvolutionTransversal E.val univ T := by
  classical
  let S : Setoid α := Relation.EqvGen.setoid fun a b ↦ b = E.val a ∨ b = D.val a
  let c := D.val * E.val
  -- On each alternating cycle, choose the cycle of `D * E` through a representative `r x`.
  let r (x : α) : α := (Quotient.mk S x).out
  have hr {x y : α} (h : S x y) : r y = r x := congrArg Quotient.out (Quotient.sound h).symm
  have hE (x : α) : c.SameCycle (r x) (E.val x) ↔ ¬ c.SameCycle (r x) x := by
    have hswap : c.SameCycle (r x) (E.val x) ↔ c.SameCycle (E.val (r x)) x := by
      simpa using D.prop.involutive.sameCycle_apply_apply_iff E.prop.involutive
        (x := E.val (r x)) (y := x)
    rw [hswap]
    refine ⟨fun h h' ↦ D.prop.not_sameCycle_self_apply E.prop (r x) (h'.trans h.symm), fun h ↦ ?_⟩
    exact ((D.prop.involutive.eqvGen_iff_sameCycle E.prop.involutive).1
      (Quotient.exact (Quotient.out_eq (Quotient.mk S x)))).resolve_left h
  refine ⟨univ.filter fun x ↦ c.SameCycle (r x) x, ⟨subset_univ _, fun x _ ↦ ?_⟩,
    ⟨subset_univ _, fun x _ ↦ ?_⟩⟩
  · have hc : D.val x = c (E.val x) := by simp [c]
    simp only [mem_filter, mem_univ, true_and, hr (.rel x (D.val x) (.inr rfl))]
    rw [hc, sameCycle_apply_right, hE, not_not]
  · simp only [mem_filter, mem_univ, true_and, hr (.rel x (E.val x) (.inl rfl))]
    rw [hE, not_not]

end TauCeti.PerfectMatching
