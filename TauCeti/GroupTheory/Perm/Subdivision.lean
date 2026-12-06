/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Subdividing the cycles of a permutation

Let `σ` permute `α` and `π` permute `β`, and let `e : α → β` follow each step of `σ` along a cycle
of `π`: `e x` and `e (σ x)` lie on one cycle of `π` for every `x`. This is the situation of a
permutation `π` whose cycles are those of `σ` with new points inserted between consecutive points,
read through the inclusion `e` of the old points. Then every cycle of `σ` is carried into a cycle
of `π` (`Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply`). If moreover every point of `β` lies
on the cycle of an old point and `σ` is one cycle on every fibre of a map `f`, then `π` is one cycle
on every fibre of a `π`-invariant map `g` extending `f`
(`Equiv.Perm.isCycleOn_fiber_of_forall_sameCycle_apply`): inserting points into the cycles of a
permutation keeps one cycle per fibre.
-/

public section

namespace Equiv.Perm

variable {α β ι : Type*} {σ : Perm α} {π : Perm β} {e : α → β}

/-- A function invariant under `π` is constant on the cycles of `π`. -/
theorem SameCycle.apply_eq_of_forall_apply_eq {g : β → ι} (hg : ∀ y, g (π y) = g y) {y z : β}
    (h : π.SameCycle y z) : g y = g z := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [ih, add_comm, zpow_add, zpow_one, mul_apply, hg]
  | pred k ih =>
    rw [ih, ← hg ((π ^ (-(k : ℤ) - 1)) y), ← mul_apply, ← zpow_one_add, add_sub_cancel]

/-- **Inserting points into cycles keeps one cycle per fibre.** Suppose `σ` is one cycle on every
fibre of `f : α → ι`, and `π` preserves a map `g : β → ι` which restricts to `f` along `e`. If `e`
carries each step of `σ` into a cycle of `π` and every point of `β` lies on the cycle of some
`e x`, then `π` is one cycle on every fibre of `g`. -/
theorem isCycleOn_fiber_of_forall_sameCycle_apply {f : α → ι} {g : β → ι}
    (hσ : ∀ i, σ.IsCycleOn {x | f x = i}) (hg : ∀ y, g (π y) = g y)
    (hge : ∀ x, g (e x) = f x) (hstep : ∀ x, π.SameCycle (e x) (e (σ x)))
    (hcover : ∀ y, ∃ x, π.SameCycle (e x) y) (i : ι) :
    π.IsCycleOn {y | g y = i} := by
  refine ⟨π.bijOn fun y => by simp [hg], fun y hy z hz => ?_⟩
  obtain ⟨x, hx⟩ := hcover y
  obtain ⟨x', hx'⟩ := hcover z
  have hxi : f x = i := by rw [← hge, hx.apply_eq_of_forall_apply_eq hg]; exact hy
  have hxi' : f x' = i := by rw [← hge, hx'.apply_eq_of_forall_apply_eq hg]; exact hz
  exact hx.symm.trans
    ((SameCycle.map_of_forall_sameCycle_apply hstep ((hσ i).2 hxi hxi')).trans hx')

end Equiv.Perm
