/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Birkhoff sums of iterates, scalar multiples and coboundaries

The Birkhoff sums of `birkhoffSum f g k` along the iterate `f^[k]` are the Birkhoff sums of `g`
along `f` at the times `k * n`, Birkhoff sums commute with scalar multiplication of the observable,
and the Birkhoff sums of a coboundary `ψ ∘ T - ψ` telescope: at time `n` and point `x` they equal
`ψ (T^[n] x) - ψ x`.

## Main results

* `TauCeti.birkhoffSum_mono` preserves the pointwise order of the summands, and
  `TauCeti.birkhoffSum_nonneg`: Birkhoff sums of a nonnegative observable are nonnegative.
* `TauCeti.monotone_birkhoffSum`: Birkhoff sums of a nonnegative observable are monotone in time.
* `TauCeti.nsmul_le_birkhoffSum`: if `a ≤ g` then `n • a ≤ birkhoffSum f g n x`.
* `TauCeti.birkhoffSum_iterate_birkhoffSum`:
  `birkhoffSum (f^[k]) (birkhoffSum f g k) n x = birkhoffSum f g (k * n) x`.
* `TauCeti.birkhoffSum_smul_apply` and `TauCeti.birkhoffSum_smul`:
  `birkhoffSum f (c • g) = c • birkhoffSum f g`.
* `TauCeti.birkhoffSum_comp_sub_self_apply`: `birkhoffSum T (ψ ∘ T - ψ) n x = ψ (T^[n] x) - ψ x`.
* `TauCeti.sum_Ico_iterate_eq_birkhoffSum`:
  `∑ s ∈ Finset.Ico a b, g (f^[s] x) = birkhoffSum f g (b - a) (f^[a] x)`.
* `TauCeti.abs_birkhoffSum_sub_le_sum`: two Birkhoff sums differ by at most the sum of bounds for
  the differences of their summands.
* `TauCeti.abs_birkhoffSum_le_nsmul`: if `|φ| ≤ C`, then `|birkhoffSum f φ n x| ≤ n • C`.
* `TauCeti.abs_birkhoffSum_add_sub_le_nsmul`: if `|φ| ≤ C`, then the Birkhoff sums over `n + m` and
  `n` steps differ by at most `m • C`.
-/

public section

namespace TauCeti

variable {α M : Type*} [AddCommMonoid M]

/-- Pointwise order of the observables gives the same order of their Birkhoff sums. -/
@[gcongr] theorem birkhoffSum_mono {T : α → α} [PartialOrder M]
    [IsOrderedAddMonoid M] {g f : α → M} (h : g ≤ f) (n : ℕ) (x : α) :
    birkhoffSum T g n x ≤ birkhoffSum T f n x := by
  unfold birkhoffSum
  exact Finset.sum_le_sum fun i _ ↦ h (T^[i] x)

/-- The Birkhoff sums of a nonnegative observable are nonnegative. -/
theorem birkhoffSum_nonneg {T : α → α} [PartialOrder M] [IsOrderedAddMonoid M] {g : α → M}
    (h : 0 ≤ g) (n : ℕ) (x : α) : 0 ≤ birkhoffSum T g n x := by
  unfold birkhoffSum
  exact Finset.sum_nonneg fun i _ ↦ h (T^[i] x)

/-- The Birkhoff sums of a nonnegative observable are monotone in the number of steps. -/
theorem monotone_birkhoffSum {T : α → α} [PartialOrder M] [IsOrderedAddMonoid M] {g : α → M}
    (h : 0 ≤ g) (x : α) : Monotone fun n ↦ birkhoffSum T g n x :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [birkhoffSum_succ_apply]
    exact le_add_of_nonneg_right (h _)

/-- If `a ≤ g` pointwise, then the Birkhoff sum of `g` at time `n` is at least `n • a`. -/
theorem nsmul_le_birkhoffSum {f : α → α} [PartialOrder M] [IsOrderedAddMonoid M] {g : α → M}
    {a : M} (h : ∀ x, a ≤ g x) (n : ℕ) (x : α) : n • a ≤ birkhoffSum f g n x := by
  simpa [birkhoffSum] using Finset.card_nsmul_le_sum (Finset.range n) (fun k ↦ g (f^[k] x)) a
    fun _ _ ↦ h _

/-- The Birkhoff sums of `birkhoffSum f g k` along `f^[k]` at time `n` are the Birkhoff sums of `g`
along `f` at time `k * n`. -/
@[simp]
theorem birkhoffSum_iterate_birkhoffSum (f : α → α) (g : α → M) (k n : ℕ) (x : α) :
    birkhoffSum (f^[k]) (birkhoffSum f g k) n x = birkhoffSum f g (k * n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ih, ← Function.iterate_mul, Nat.mul_succ,
      birkhoffSum_add_right_apply]

/-- The Birkhoff sums of a scalar multiple `c • g` are the scalar multiples of the Birkhoff sums of
`g`. -/
theorem birkhoffSum_smul_apply {R : Type*} [DistribSMul R M] (f : α → α) (c : R) (g : α → M)
    (n : ℕ) (x : α) : birkhoffSum f (c • g) n x = c • birkhoffSum f g n x := by
  simp [birkhoffSum, Finset.smul_sum]

/-- The Birkhoff sums of a scalar multiple `c • g` are the scalar multiples of the Birkhoff sums of
`g`. -/
theorem birkhoffSum_smul {R : Type*} [DistribSMul R M] (f : α → α) (c : R) (g : α → M) :
    birkhoffSum f (c • g) = c • birkhoffSum f g :=
  funext₂ <| birkhoffSum_smul_apply f c g

/-- The Birkhoff sums of a coboundary `ψ ∘ T - ψ` telescope: at time `n` they equal
`ψ (T^[n] x) - ψ x`. -/
@[simp]
theorem birkhoffSum_comp_sub_self_apply {X G : Type*} [AddCommGroup G] (T : X → X) (ψ : X → G)
    (n : ℕ) (x : X) :
    birkhoffSum T (ψ ∘ T - ψ) n x = ψ (T^[n] x) - ψ x := by
  rw [birkhoffSum_sub_apply, birkhoffSum_comp_apply, birkhoffSum_apply_sub_birkhoffSum]

/-- A sum of `g (f^[s] x)` over `s ∈ Finset.Ico a b` equals the Birkhoff sum of length `b - a`
starting at `f^[a] x`. -/
theorem sum_Ico_iterate_eq_birkhoffSum (f : α → α) (g : α → M) (a b : ℕ) (x : α) :
    ∑ s ∈ Finset.Ico a b, g (f^[s] x) = birkhoffSum f g (b - a) (f^[a] x) := by
  rw [Finset.sum_Ico_eq_sum_range, birkhoffSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm a i, Function.iterate_add_apply]

/-- Two Birkhoff sums differ by at most the sum of bounds for the differences of their summands. -/
theorem abs_birkhoffSum_sub_le_sum {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {f : α → α} {φ : α → G} {g : ℕ → G} {n : ℕ} {x y : α}
    (h : ∀ j < n, |φ (f^[j] x) - φ (f^[j] y)| ≤ g j) :
    |birkhoffSum f φ n x - birkhoffSum f φ n y| ≤ ∑ j ∈ Finset.range n, g j := by
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_range.mp hj))

/-- If `|φ| ≤ C`, then the Birkhoff sums of `φ` over `n` steps are bounded by `n • C`. For a
continuous `φ : C(X, ℝ)` on a compact space, `φ.norm_coe_le_norm` gives this with `C = ‖φ‖`. -/
theorem abs_birkhoffSum_le_nsmul {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {φ : α → G} {C : G} (h : ∀ x, |φ x| ≤ C) (f : α → α) (n : ℕ) (x : α) :
    |birkhoffSum f φ n x| ≤ n • C := by
  rw [birkhoffSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun k ↦ |φ (f^[k] x)|) C fun k _ ↦ h _

/-- If `|φ| ≤ C`, then `m` further steps change a Birkhoff sum of `φ` by at most `m • C`. -/
theorem abs_birkhoffSum_add_sub_le_nsmul {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {φ : α → G} {C : G} (h : ∀ x, |φ x| ≤ C) (f : α → α) (n m : ℕ) (x : α) :
    |birkhoffSum f φ (n + m) x - birkhoffSum f φ n x| ≤ m • C := by
  rw [birkhoffSum_add_right_apply, add_sub_cancel_left]
  exact abs_birkhoffSum_le_nsmul h f m _

end TauCeti
