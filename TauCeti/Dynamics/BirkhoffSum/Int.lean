/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Birkhoff sums of a bijection at integer times

For a bijection `T` of `α` and an observable `g : α → M` in an additive commutative group, the
Birkhoff sums `birkhoffSum T g n x = ∑ k < n, g (T^[k] x)` extend to negative times: at time `-n`
the sum is `-∑ k ∈ [1, n], g (T^(-k) x)`. The extension `TauCeti.birkhoffSumInt T g : ℤ → α → M`
is the unique one satisfying the cocycle identity

`birkhoffSumInt T g (m + n) x = birkhoffSumInt T g m x + birkhoffSumInt T g n ((T ^ m) x)`

(`TauCeti.birkhoffSumInt_add`).

## Main definitions

* `TauCeti.birkhoffSumInt T g n x`: the Birkhoff sum at the integer time `n`.

## Main results

* `TauCeti.birkhoffSumInt_natCast`, `TauCeti.birkhoffSumInt_neg_natCast`: the values at natural
  times and at their negatives.
* `TauCeti.birkhoffSumInt_neg_natCast_eq_inv`: at negative times it is minus a Birkhoff sum along
  the inverse of `T`.
* `TauCeti.birkhoffSumInt_add_one`, `TauCeti.birkhoffSumInt_add`, `TauCeti.birkhoffSumInt_neg`:
  the cocycle identity.
* `TauCeti.birkhoffSumInt_comp`: naturality under maps intertwining two bijections.
-/

public section

namespace TauCeti

variable {α M : Type*} [AddCommGroup M]

/-- The Birkhoff sum of `g` along the bijection `T` at an integer time: `birkhoffSum T g n x` at
`n ≥ 0`, and `-birkhoffSum T g n ((T ^ (-n)) x)` at `-n < 0`. -/
def birkhoffSumInt (T : Equiv.Perm α) (g : α → M) : ℤ → α → M
  | .ofNat n, x => birkhoffSum T g n x
  | .negSucc n, x => -birkhoffSum T g (n + 1) ((T ^ (Int.negSucc n)) x)

variable (T : Equiv.Perm α) (g : α → M)

/-- At natural times the integer Birkhoff sum is the Birkhoff sum. -/
@[simp]
theorem birkhoffSumInt_natCast (n : ℕ) (x : α) :
    birkhoffSumInt T g n x = birkhoffSum T g n x :=
  (rfl)

@[simp]
theorem birkhoffSumInt_zero (x : α) : birkhoffSumInt T g 0 x = 0 :=
  (birkhoffSumInt_natCast T g 0 x).trans (by simp)

/-- At the negative of a natural time, the integer Birkhoff sum is minus the Birkhoff sum started
from the earlier point. -/
theorem birkhoffSumInt_neg_natCast (n : ℕ) (x : α) :
    birkhoffSumInt T g (-n) x = -birkhoffSum T g n ((T ^ (-n : ℤ)) x) := by
  cases n with
  | zero => simp
  | succ n => rfl

/-- The one-step cocycle identity. -/
theorem birkhoffSumInt_add_one (n : ℤ) (x : α) :
    birkhoffSumInt T g (n + 1) x = birkhoffSumInt T g n x + g ((T ^ n) x) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [← Nat.cast_succ, birkhoffSumInt_natCast, birkhoffSumInt_natCast, birkhoffSum_succ_apply,
      zpow_natCast, Equiv.Perm.iterate_eq_pow]
  · cases n with
    | zero => simpa [birkhoffSum_one] using birkhoffSumInt_natCast T g 1 x
    | succ n =>
      have h : T ((T ^ (-((n + 1 : ℕ) : ℤ))) x) = (T ^ (-(n : ℤ))) x := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2
        push_cast
        ring
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, birkhoffSumInt_neg_natCast,
        birkhoffSumInt_neg_natCast, birkhoffSum_succ_apply', h]
      abel

@[simp]
theorem birkhoffSumInt_one (x : α) : birkhoffSumInt T g 1 x = g x := by
  simpa using birkhoffSumInt_add_one T g 0 x

/-- The cocycle identity for Birkhoff sums at integer times. -/
theorem birkhoffSumInt_add (m n : ℤ) (x : α) :
    birkhoffSumInt T g (m + n) x =
      birkhoffSumInt T g m x + birkhoffSumInt T g n ((T ^ m) x) := by
  have step (n : ℤ) : (T ^ (m + n)) x = (T ^ n) ((T ^ m) x) := by
    rw [add_comm, zpow_add, Equiv.Perm.mul_apply]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, birkhoffSumInt_add_one, birkhoffSumInt_add_one, ih, step, add_assoc]
  | pred n ih =>
    have h₁ := birkhoffSumInt_add_one T g (m + (-n - 1)) x
    have h₂ := birkhoffSumInt_add_one T g (-n - 1) ((T ^ m) x)
    rw [show m + (-(n : ℤ) - 1) + 1 = m + -n by ring, ih, step] at h₁
    rw [show -(n : ℤ) - 1 + 1 = -n by ring] at h₂
    rw [h₂, ← add_assoc] at h₁
    exact (add_right_cancel h₁).symm

/-- The Birkhoff sum at time `-n` is minus the Birkhoff sum at time `n` of the earlier point. -/
theorem birkhoffSumInt_neg (n : ℤ) (x : α) :
    birkhoffSumInt T g (-n) x = -birkhoffSumInt T g n ((T ^ (-n)) x) := by
  have h := birkhoffSumInt_add T g (-n) n x
  rw [neg_add_cancel, birkhoffSumInt_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- At the negative of a natural time, the integer Birkhoff sum is minus the Birkhoff sum along the
inverse, started from the previous point. -/
theorem birkhoffSumInt_neg_natCast_eq_inv (n : ℕ) (x : α) :
    birkhoffSumInt T g (-n) x = -birkhoffSum ⇑T⁻¹ g n (T⁻¹ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := birkhoffSumInt_add_one T g (-(n + 1 : ℕ)) x
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -n by push_cast; ring, ih, eq_comm, ← eq_sub_iff_add_eq] at h
    rw [h, birkhoffSum_succ_apply, Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.mul_apply, ← pow_succ,
      inv_pow, ← zpow_natCast, ← zpow_neg]
    abel

/-- Birkhoff sums at integer times are natural in the system: a map intertwining `T` and `S` carries
the sums of an observable of the target to those of its pullback. -/
theorem birkhoffSumInt_comp {β : Type*} {S : Equiv.Perm β} {π : α → β}
    (hπ : ∀ x, π (T x) = S (π x)) (f : β → M) (n : ℤ) (x : α) :
    birkhoffSumInt T (f ∘ π) n x = birkhoffSumInt S f n (π x) := by
  have hz (n : ℤ) (x : α) : π ((T ^ n) x) = (S ^ n) (π x) :=
    Function.Semiconj.perm_zpow_right (g := π) (σ := T) (τ := S) hπ n x
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [birkhoffSumInt_add_one, birkhoffSumInt_add_one, ih, Function.comp_apply, hz]
  | pred n ih =>
    have h₁ := birkhoffSumInt_add_one T (f ∘ π) (-n - 1) x
    have h₂ := birkhoffSumInt_add_one S f (-n - 1) (π x)
    rw [sub_add_cancel] at h₁ h₂
    rw [ih, h₂, Function.comp_apply, hz] at h₁
    exact (add_right_cancel h₁).symm

end TauCeti
