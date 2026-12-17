/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Option
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Splice

/-!
# Orbit counts of permutations of `Option α`

A permutation `τ` of `α` extends to `Option α` by the fixed point `none`, as `optionCongr τ`. This
adds one orbit. Multiplying the extension by the transposition of `none` and `some a` inserts
`none` into the orbit of `a` instead, which keeps the number of orbits. By Mathlib's
`Equiv.Perm.decomposeOption` every permutation of `Option α` arises in exactly one of these ways.

## Main results

* `Equiv.Perm.orbitCount_optionCongr`: `optionCongr τ` has one orbit more than `τ`, if it has
  finitely many.
* `TauCeti.orbitCount_swap_none_some_mul_optionCongr`: `swap none (some a) * optionCongr τ` has as
  many orbits as `τ`.
-/

public section

open Equiv Equiv.Perm

namespace TauCeti

variable {α : Type*}

/-- Adjoining `none` as a fixed point adds one orbit, if there are finitely many orbits. -/
@[simp] theorem _root_.Equiv.Perm.orbitCount_optionCongr (τ : Perm α)
    [Finite (Quotient (SameCycle.setoid (optionCongr τ)))] :
    orbitCount (optionCongr τ) = orbitCount τ + 1 :=
  (orbitCount_add_one_eq_of_semiconj (f := some) (p := none) (Option.some_injective α)
    Option.some_ne_none (fun _ hy ↦ Option.ne_none_iff_exists.1 hy) fun x ↦ by simp).symm

/-- Inserting `none` into the orbit of `a` keeps the number of orbits. -/
@[simp] theorem orbitCount_swap_none_some_mul_optionCongr [DecidableEq α] (a : α)
    (τ : Perm α) : orbitCount (swap none (some a) * optionCongr τ) = orbitCount τ := by
  rw [orbitCount_mul_comm, swap_comm, orbitCount_def, orbitCount_def]
  exact Nat.card_congr (orbitQuotientEquivSplice τ (optionCongr τ) some none a
    (Option.some_injective α) Option.some_ne_none
    (fun _ hy ↦ Option.ne_none_iff_exists.1 hy) fun x ↦ by simp).symm

end TauCeti
