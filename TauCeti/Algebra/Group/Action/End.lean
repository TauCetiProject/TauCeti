/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Data.Set.Operations

/-!
# Actions of `MulAut` and `Equiv.Perm`

This file collects laws for the actions of the automorphisms of a monoid and of the permutations of
a type: conjugation, the coordinates of `mulAutArrow`, the dual action and the tautological action.

A group `G` acts on any type `α` with an action of `MulAut G` through the inner automorphisms,
`s ↦ MulAut.conj s • (-)`. This file records the laws making this an action of `G` in the form
`MulAut.conj s • a`, in which Mathlib writes the conjugate `sHs⁻¹` of a subgroup `H`.

Mathlib's `mulAutArrow` lets a group `G` acting on `A` act on `A → M` by multiplicative
automorphisms. This file also records that action's evaluation formula in plain coordinates,
supporting coordinate calculations in semidirect products built from `mulAutArrow`, particularly
arbitrary-action permutation wreath products.

An action of a monoid `Γ` by automorphisms of a monoid `M` gives the dual action on the
homomorphisms `M →* A` to a commutative monoid.

A permutation of `α` acts on `α` by itself.

## Main definitions

* `MonoidHom.dualAction`: the action on `M →* A` that is dual to an action on `M`.

## Main results

* `TauCeti.conj_one_smul`, `TauCeti.conj_mul_smul`, `TauCeti.conj_inv_smul_smul`: conjugation is
  an action of `G` on any type on which `MulAut G` acts, for instance on the subgroups of `G`.
* `TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul`: `mulAutArrow g f a = f (g⁻¹ • a)`.
* `TauCeti.arrowAction_smul_eq_comp`, `TauCeti.arrowAction_smul_apply`: under Mathlib's
  `arrowAction`, `g • x = x ∘ (g⁻¹ • ·)`, that is `(g • x) a = x (g⁻¹ • a)`.
* `TauCeti.forall_arrowAction_smul_eq_iff`: if `G` acts transitively on `A`, the functions `A → B`
  fixed under `arrowAction` are the constant ones.
* `Equiv.Perm.toPerm_eq_self`: the permutation by which `σ : Equiv.Perm α` acts on `α` is `σ`.
-/

public section

namespace MonoidHom

variable {Γ M : Type*} [Monoid Γ] [MulOneClass M]

/-- The action of a monoid `Γ` on the homomorphisms `M →* A` that is dual to an action by
automorphisms on `M`: the element `γ` sends `χ` to `m ↦ χ (γ⁻¹ • m)`, where `γ⁻¹ •` is the inverse
of the automorphism `γ •`. -/
def dualAction (β : Γ →* MulAut M) (A : Type*) [CommMonoid A] : Γ →* MulAut (M →* A) where
  toFun γ := (β γ).monoidHomCongrLeft
  map_one' := by ext χ m; simp [MulAut.one_def]
  map_mul' γ δ := by ext χ m; simp [MulAut.mul_def]

@[simp]
theorem dualAction_apply (β : Γ →* MulAut M) {A : Type*} [CommMonoid A] (γ : Γ) (χ : M →* A)
    (m : M) : β.dualAction A γ χ m = χ ((β γ).symm m) := by
  simp [dualAction]

/-- The dual of the trivial action is trivial. -/
@[simp]
theorem dualAction_one (A : Type*) [CommMonoid A] : (1 : Γ →* MulAut M).dualAction A = 1 := by
  ext γ χ m
  simp [MulAut.one_def]

end MonoidHom

namespace Equiv.Perm

/-- The permutation of `α` by which `σ : Perm α` acts on `α` is `σ` itself. -/
@[simp]
theorem toPerm_eq_self {α : Type*} (σ : Perm α) : MulAction.toPerm σ = σ :=
  Equiv.ext fun a ↦ by rw [MulAction.toPerm_apply, Perm.smul_def]

end Equiv.Perm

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

/-- If `G` acts transitively on `A`, the words `w : A → B` fixed by permuting the letters are the
constant ones. -/
theorem forall_arrowAction_smul_eq_iff [MulAction.IsPretransitive G A] [Nonempty A] {w : A → B} :
    letI := arrowAction (G := G) (A := A) (B := B)
    (∀ g : G, g • w = w) ↔ w ∈ Set.range (Function.const A) := by
  let := arrowAction (G := G) (A := A) (B := B)
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨w a, funext fun a' ↦ ?_⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a a'
    rw [Function.const_apply, ← congrFun (h g) (g • a), arrowAction_smul_apply, inv_smul_smul]
  · rintro ⟨b, rfl⟩ g
    exact arrowAction_smul_eq_comp g _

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
