/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Birkhoff sums of a bijection at integer times

For a bijection `T` of `α` and an observable `g : α → M` in an additive commutative group, the
Birkhoff sums `birkhoffSum T g n x = ∑ k < n, g (T^[k] x)` extend to negative times: at time `-n`
the sum is `-∑ k ∈ [1, n], g (T^(-k) x)`. The extension `TauCeti.birkhoffSumInt T g : ℤ → α → M`
is the unique one satisfying the cocycle identity

`birkhoffSumInt T g (m + n) x = birkhoffSumInt T g m x + birkhoffSumInt T g n ((T ^ m) x)`

(`TauCeti.birkhoffSumInt_add_right_apply`).

## Main definitions

* `TauCeti.birkhoffSumInt T g n x`: the Birkhoff sum at the integer time `n`.

## Main results

* `TauCeti.birkhoffSumInt_natCast_apply`, `TauCeti.birkhoffSumInt_neg_natCast_apply`: the values at
  natural times and at their negatives.
* `TauCeti.birkhoffSumInt_neg_natCast_eq_inv`: at negative times it is minus a Birkhoff sum along
  the inverse of `T`.
* `TauCeti.birkhoffSumInt_add_one_apply`, `TauCeti.birkhoffSumInt_sub_one_apply`,
  `TauCeti.birkhoffSumInt_add_right_apply`, `TauCeti.birkhoffSumInt_neg_right_apply`: the cocycle
  identity.
* `TauCeti.map_birkhoffSumInt`, `TauCeti.birkhoffSumInt_add_apply`,
  `TauCeti.birkhoffSumInt_neg_apply`, `TauCeti.birkhoffSumInt_sub_apply`: the sums of the image of
  an observable under an additive homomorphism, and of sums, negatives and differences of
  observables.
* `TauCeti.birkhoffSumInt_congr`: the sums depend only on the observable along the orbit.
* `Function.Semiconj.birkhoffSumInt_comp`: naturality under maps intertwining two bijections.
* `TauCeti.birkhoffSumInt_const_apply`: the sums of a constant.
* `TauCeti.birkhoffSumInt_neg_natCast_le`: the bound on the sums at negative times of an observable
  that is bounded below.
* `TauCeti.measurable_birkhoffSumInt`: measurability along a measurable automorphism.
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
theorem birkhoffSumInt_natCast_apply (n : ℕ) (x : α) :
    birkhoffSumInt T g n x = birkhoffSum T g n x :=
  (rfl)

@[simp]
theorem birkhoffSumInt_zero_apply (x : α) : birkhoffSumInt T g 0 x = 0 :=
  (birkhoffSumInt_natCast_apply T g 0 x).trans (by simp)

/-- At the negative of a natural time, the integer Birkhoff sum is minus the Birkhoff sum started
from the earlier point. -/
theorem birkhoffSumInt_neg_natCast_apply (n : ℕ) (x : α) :
    birkhoffSumInt T g (-n) x = -birkhoffSum T g n ((T ^ (-n : ℤ)) x) := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.cast_succ, ← Int.negSucc_eq, birkhoffSumInt]

/-- The one-step cocycle identity. -/
theorem birkhoffSumInt_add_one_apply (n : ℤ) (x : α) :
    birkhoffSumInt T g (n + 1) x = birkhoffSumInt T g n x + g ((T ^ n) x) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [← Nat.cast_succ, birkhoffSumInt_natCast_apply, birkhoffSumInt_natCast_apply,
      birkhoffSum_succ_apply, zpow_natCast, Equiv.Perm.iterate_eq_pow]
  · cases n with
    | zero => simpa [birkhoffSum_one] using birkhoffSumInt_natCast_apply T g 1 x
    | succ n =>
      have h : T ((T ^ (-((n + 1 : ℕ) : ℤ))) x) = (T ^ (-(n : ℤ))) x := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2
        push_cast
        ring
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring,
        birkhoffSumInt_neg_natCast_apply, birkhoffSumInt_neg_natCast_apply,
        birkhoffSum_succ_apply', h]
      abel

/-- The one-step cocycle identity, backwards in time. -/
theorem birkhoffSumInt_sub_one_apply (n : ℤ) (x : α) :
    birkhoffSumInt T g (n - 1) x = birkhoffSumInt T g n x - g ((T ^ (n - 1)) x) := by
  rw [eq_sub_iff_add_eq, ← birkhoffSumInt_add_one_apply, sub_add_cancel]

@[simp]
theorem birkhoffSumInt_one_apply (x : α) : birkhoffSumInt T g 1 x = g x := by
  simpa using birkhoffSumInt_add_one_apply T g 0 x

/-- The cocycle identity for Birkhoff sums at integer times. -/
theorem birkhoffSumInt_add_right_apply (m n : ℤ) (x : α) :
    birkhoffSumInt T g (m + n) x =
      birkhoffSumInt T g m x + birkhoffSumInt T g n ((T ^ m) x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, birkhoffSumInt_add_one_apply, birkhoffSumInt_add_one_apply, ih, add_comm m,
      T.zpow_add_apply, add_assoc]
  | pred n ih =>
    rw [← add_sub_assoc, birkhoffSumInt_sub_one_apply, birkhoffSumInt_sub_one_apply, ih,
      add_sub_assoc m, add_comm m, T.zpow_add_apply, add_sub_assoc]

/-- The Birkhoff sum at time `-n` is minus the Birkhoff sum at time `n` of the earlier point. -/
theorem birkhoffSumInt_neg_right_apply (n : ℤ) (x : α) :
    birkhoffSumInt T g (-n) x = -birkhoffSumInt T g n ((T ^ (-n)) x) := by
  have h := birkhoffSumInt_add_right_apply T g (-n) n x
  rw [neg_add_cancel, birkhoffSumInt_zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- At the negative of a natural time, the integer Birkhoff sum is minus the Birkhoff sum along the
inverse, started from the previous point. -/
theorem birkhoffSumInt_neg_natCast_eq_inv (n : ℕ) (x : α) :
    birkhoffSumInt T g (-n) x = -birkhoffSum ⇑T⁻¹ g n (T⁻¹ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : (⇑T⁻¹)^[n] (T⁻¹ x) = (T ^ (-(n : ℤ) - 1)) x := by
      rw [zpow_sub_one, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.mul_apply,
        Equiv.Perm.iterate_eq_pow]
    rw [Nat.cast_succ, neg_add', birkhoffSumInt_sub_one_apply, ih, birkhoffSum_succ_apply, hx]
    abel

/-- The Birkhoff sums of `g` at `x` and of `f` at `y` agree when `g` along the orbit of `x` agrees
with `f` along the orbit of `y`. -/
theorem birkhoffSumInt_congr {β : Type*} {S : Equiv.Perm β} {f : β → M} {x : α} {y : β}
    (h : ∀ n : ℤ, g ((T ^ n) x) = f ((S ^ n) y)) (n : ℤ) :
    birkhoffSumInt T g n x = birkhoffSumInt S f n y := by
  induction n using Int.induction_on with
  | zero => rw [birkhoffSumInt_zero_apply, birkhoffSumInt_zero_apply]
  | succ n ih => rw [birkhoffSumInt_add_one_apply, birkhoffSumInt_add_one_apply, ih, h]
  | pred n ih => rw [birkhoffSumInt_sub_one_apply, birkhoffSumInt_sub_one_apply, ih, h]

/-- Birkhoff sums at integer times are natural in the system: a map intertwining `T` and `S` carries
the sums of an observable of the target to those of its pullback. -/
theorem _root_.Function.Semiconj.birkhoffSumInt_comp {β : Type*} {T : Equiv.Perm α}
    {S : Equiv.Perm β} {π : α → β} (hπ : Function.Semiconj π T S) (f : β → M) (n : ℤ) (x : α) :
    birkhoffSumInt T (f ∘ π) n x = birkhoffSumInt S f n (π x) :=
  birkhoffSumInt_congr T (f ∘ π) (fun n ↦ congrArg f (hπ.perm_zpow_right n x)) n

/-- An additive homomorphism carries the Birkhoff sums of an observable to those of its image. -/
theorem map_birkhoffSumInt {F N : Type*} [AddCommGroup N] [FunLike F M N] [AddMonoidHomClass F M N]
    (φ : F) (T : Equiv.Perm α) (g : α → M) (n : ℤ) (x : α) :
    φ (birkhoffSumInt T g n x) = birkhoffSumInt T (φ ∘ g) n x := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [birkhoffSumInt_natCast_apply, birkhoffSumInt_natCast_apply, map_birkhoffSum]
  · rw [birkhoffSumInt_neg_natCast_apply, birkhoffSumInt_neg_natCast_apply, map_neg,
      map_birkhoffSum]

/-- The Birkhoff sums of a sum of observables. -/
theorem birkhoffSumInt_add_apply (g g' : α → M) (n : ℤ) (x : α) :
    birkhoffSumInt T (g + g') n x = birkhoffSumInt T g n x + birkhoffSumInt T g' n x := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [birkhoffSumInt_natCast_apply, birkhoffSum_add_apply]
  · simp only [birkhoffSumInt_neg_natCast_apply, birkhoffSum_add_apply, neg_add]

/-- The Birkhoff sums of the negative of an observable. -/
theorem birkhoffSumInt_neg_apply (n : ℤ) (x : α) :
    birkhoffSumInt T (-g) n x = -birkhoffSumInt T g n x :=
  (map_birkhoffSumInt (negAddMonoidHom : M →+ M) T g n x).symm

/-- The Birkhoff sums of a difference of observables. -/
theorem birkhoffSumInt_sub_apply (g g' : α → M) (n : ℤ) (x : α) :
    birkhoffSumInt T (g - g') n x = birkhoffSumInt T g n x - birkhoffSumInt T g' n x := by
  rw [sub_eq_add_neg, birkhoffSumInt_add_apply, birkhoffSumInt_neg_apply, sub_eq_add_neg]

/-- The Birkhoff sums of a constant are its multiples. -/
@[simp]
theorem birkhoffSumInt_const_apply (a : M) (n : ℤ) (x : α) :
    birkhoffSumInt T (fun _ ↦ a) n x = n • a := by
  induction n using Int.induction_on with
  | zero => rw [birkhoffSumInt_zero_apply, zero_zsmul]
  | succ n ih => rw [birkhoffSumInt_add_one_apply, ih, add_one_zsmul]
  | pred n ih => rw [birkhoffSumInt_sub_one_apply, ih, sub_one_zsmul, sub_eq_add_neg]

section Order

variable [PartialOrder M] [IsOrderedAddMonoid M] {T g} {a : M}

/-- If `a ≤ g` then the Birkhoff sum of `g` at the time `-n ≤ 0` is at most `-(n • a)`. -/
theorem birkhoffSumInt_neg_natCast_le (h : ∀ x, a ≤ g x) (n : ℕ) (x : α) :
    birkhoffSumInt T g (-n) x ≤ -(n • a) := by
  rw [birkhoffSumInt_neg_natCast_apply]
  exact neg_le_neg (nsmul_le_birkhoffSum h n _)

end Order

/-- The Birkhoff sums at integer times of a measurable observable are measurable. -/
@[fun_prop]
theorem measurable_birkhoffSumInt [MeasurableSpace α] [MeasurableSpace M] [MeasurableAdd₂ M]
    [MeasurableSub₂ M] (T : α ≃ᵐ α) {g : α → M} (hg : Measurable g) (n : ℤ) :
    Measurable (birkhoffSumInt T.toEquiv g n) := by
  induction n using Int.induction_on with
  | zero => simpa only [funext (birkhoffSumInt_zero_apply T.toEquiv g)] using measurable_const
  | succ n ih =>
    rw [funext (birkhoffSumInt_add_one_apply T.toEquiv g n)]
    exact ih.add (hg.comp (T.measurable_toEquiv_zpow n))
  | pred n ih =>
    rw [funext (birkhoffSumInt_sub_one_apply T.toEquiv g (-n))]
    exact ih.sub (hg.comp (T.measurable_toEquiv_zpow _))

end TauCeti
