/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End

/-!
# Evaluation in `Function.End`, and actions of `MulAut`

Mathlib states multiplication and the identity of the monoid `Function.End α` of self-maps of
`α` only as equalities of functions (`Function.End.mul_def`, `Function.End.one_def`), and states
nothing about its powers, which are iterates by definition. This file adds the pointwise forms as
simp lemmas, mirroring `Equiv.Perm.mul_apply`, `Equiv.Perm.one_apply` and `Equiv.Perm.coe_pow`,
so that `simp` evaluates `(f * g) a`, `(1 : Function.End α) a` and `(f ^ n) a`, for instance
after `map_mul`, `map_one` or `map_pow` has rewritten the image under a monoid homomorphism to
`Function.End α`.

A group `G` acts on any type `α` with an action of `MulAut G` through the inner automorphisms,
`s ↦ MulAut.conj s • (-)`. This file records the laws making this an action of `G` in the form
`MulAut.conj s • a`, in which Mathlib writes the conjugate `sHs⁻¹` of a subgroup `H`.

Mathlib's `mulAutArrow` lets a group `G` acting on `A` act on `A → M` by multiplicative
automorphisms. This file also records that action's evaluation formula in plain coordinates,
supporting coordinate calculations in semidirect products built from `mulAutArrow`, particularly
arbitrary-action permutation wreath products.

## Main results

* `Function.End.mul_apply`, `Function.End.one_apply`, `Function.End.pow_apply`:
  `(f * g) a = f (g a)`, `(1 : Function.End α) a = a` and `(f ^ n) a = f^[n] a`.
* `TauCeti.conj_one_smul`, `TauCeti.conj_mul_smul`, `TauCeti.conj_inv_smul_smul`: conjugation is
  an action of `G` on any type on which `MulAut G` acts, for instance on the subgroups of `G`.
* `TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul`: `mulAutArrow g f a = f (g⁻¹ • a)`.
* `TauCeti.arrowAction_smul_eq_comp`, `TauCeti.arrowAction_smul_apply`: under Mathlib's
  `arrowAction`, `g • x = x ∘ (g⁻¹ • ·)`, that is `(g • x) a = x (g⁻¹ • a)`.
-/

public section

namespace Function.End

variable {α : Type*}

/-- Multiplication in `Function.End α` is composition: `(f * g) a = f (g a)`. -/
@[simp]
theorem mul_apply (f g : Function.End α) (a : α) : (f * g) a = f (g a) := rfl

/-- The identity of `Function.End α` is the identity map: `(1 : Function.End α) a = a`. -/
@[simp]
theorem one_apply (a : α) : (1 : Function.End α) a = a := rfl

/-- Powers in `Function.End α` are iterates: `(f ^ n) a = f^[n] a`. -/
@[simp]
theorem pow_apply (f : Function.End α) (n : ℕ) (a : α) : (f ^ n) a = f^[n] a := rfl

end Function.End

namespace TauCeti

section Conj

variable {G α : Type*} [Group G] [MulAction (MulAut G) α]

/-- Conjugating by `1` acts trivially, for instance on the subgroups of `G`. -/
theorem conj_one_smul (a : α) : MulAut.conj (1 : G) • a = a := by
  simp

/-- Conjugating by `s * t` is conjugating by `t` and then by `s`, for instance on the subgroups
of `G`. -/
theorem conj_mul_smul (s t : G) (a : α) :
    MulAut.conj (s * t) • a = MulAut.conj s • (MulAut.conj t • a) := by
  rw [map_mul, mul_smul]

/-- Conjugating by `s⁻¹` undoes conjugating by `s`, for instance on the subgroups of `G`. -/
theorem conj_inv_smul_smul (s : G) (a : α) : MulAut.conj s⁻¹ • (MulAut.conj s • a) = a := by
  rw [map_inv, inv_smul_smul]

end Conj

section ArrowAction

variable {G A B : Type*} [Group G] [MulAction G A]

/-- Under `arrowAction`, a group acts on `A → B` by reindexing: `g • x = x ∘ (g⁻¹ • ·)`. -/
-- This is the defining equation of `arrowAction`. Mathlib's simps lemma `arrowAction_smul` is
-- stated with a bare `SMul.smul` and does not rewrite `g • x`.
theorem arrowAction_smul_eq_comp (g : G) (x : A → B) :
    letI := arrowAction (G := G) (A := A) (B := B)
    g • x = x ∘ (g⁻¹ • ·) :=
  (rfl)

/-- Under `arrowAction`, `(g • x) a = x (g⁻¹ • a)`. -/
theorem arrowAction_smul_apply (g : G) (x : A → B) (a : A) :
    letI := arrowAction (G := G) (A := A) (B := B)
    (g • x) a = x (g⁻¹ • a) :=
  (rfl)

end ArrowAction

variable {G M A : Type*} [Group G] [MulAction G A] [Monoid M]

/-- The automorphism `mulAutArrow g` of `A → M` evaluates coordinates through `g⁻¹`:
`mulAutArrow g f a = f (g⁻¹ • a)`. -/
-- `mulAutArrow_apply_apply` leaves `(g • f) a` for the non-instance `arrowAction`; its
-- `arrowAction_smul` is stated with a bare `SMul.smul` and does not match, so the remaining
-- step is the defining equation of that action. The `high` priority makes `simp` use this
-- lemma before Mathlib's `mulAutArrow_apply_apply`, which has the same left-hand side.
@[simp high]
theorem mulAutArrow_apply_apply_eq_apply_inv_smul (g : G) (f : A → M) (a : A) :
    mulAutArrow g f a = f (g⁻¹ • a) := by
  rw [mulAutArrow_apply_apply]
  rfl

end TauCeti
