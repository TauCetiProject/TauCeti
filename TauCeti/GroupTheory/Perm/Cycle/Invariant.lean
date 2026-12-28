/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Cycle.SameCycle

/-!
# Functions invariant along part of a cycle

A function `f` with `f (σ z) = f z` for every `z` is constant on the orbits of the permutation
`σ` (`Equiv.Perm.SameCycle.apply_eq_of_apply_eq`). On a finite type one exception is harmless:
if `f (σ z) = f z` for every `z ≠ y`, then `f` is constant on the orbit of `y`, since the orbit
from any of its points reaches `y` before it crosses the exceptional step from `y` to `σ y`. This
is how the coefficient of a `1`-chain without corners along a closed curve, read along the
successive segments of the curve, is seen to be the same on every segment, given that it does not
change at any point but one.

The function may also be invariant only on a set `s` with `σ s ⊆ s`. Then it takes the same value at
any two points of `s` in the same orbit (`Equiv.Perm.SameCycle.apply_eq_of_mapsTo`), and `s`
contains the whole orbit of each of its periodic points (`Equiv.Perm.SameCycle.mem_of_mapsTo`).
-/

public section

namespace Equiv.Perm.SameCycle

variable {α : Type*} {β : Sort*} {σ : Equiv.Perm α} {x y : α} {f : α → β}

/-- A function invariant under one application of a finite permutation at every point other than
`y` takes the value it has at `y` everywhere on the orbit of `y`. -/
theorem apply_eq_of_forall_ne_apply_eq [Finite α] (hσ : σ.SameCycle x y)
    (hf : ∀ z, z ≠ y → f (σ z) = f z) : f x = f y := by
  obtain ⟨k, hk⟩ := hσ.exists_nat_pow_eq
  clear hσ
  induction k generalizing x with
  | zero => rw [← hk, pow_zero, Equiv.Perm.one_apply]
  | succ k ih =>
    by_cases hxy : x = y
    · rw [hxy]
    · rw [← hf x hxy]
      exact ih (by rwa [pow_succ, Equiv.Perm.mul_apply] at hk)

/-- A set that a permutation maps into itself contains the whole orbit of each of its periodic
points. -/
theorem mem_of_mapsTo {s : Set α} (hσ : σ.SameCycle x y) (hx : x ∈ Function.periodicPts σ)
    (hs : Set.MapsTo σ s s) (hxs : x ∈ s) : y ∈ s := by
  obtain ⟨n, -, rfl⟩ := hσ.exists_pos_pow_eq_of_mem_periodicPts hx
  exact hs.perm_pow n hxs

/-- Let `s` be a set that a permutation maps into itself. A function invariant under one application
of the permutation at every point of `s` takes the same value at any two points of `s` in the same
orbit. -/
theorem apply_eq_of_mapsTo {s : Set α} (hσ : σ.SameCycle x y) (hs : Set.MapsTo σ s s)
    (hf : ∀ z ∈ s, f (σ z) = f z) (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have key {z : α} (hz : z ∈ s) (n : ℕ) : f (σ^[n] z) = f z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hf _ (hs.iterate n hz), ih]
  obtain ⟨n, rfl⟩ | ⟨n, rfl⟩ := (sameCycle_iff_exists_iterate_or_exists_iterate σ).1 hσ
  · exact (key hx n).symm
  · exact key hy n

end Equiv.Perm.SameCycle
