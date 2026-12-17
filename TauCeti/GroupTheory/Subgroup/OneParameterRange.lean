/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The image of a one-parameter group

`Subgroup.oneParameterRange` is the image of an additive-to-multiplicative map on
the real numbers. Its orbits are exactly the ranges of the corresponding trajectories.
-/

public section

open Set MulAction

namespace Subgroup

variable {G : Type*} [Group G] (u : ℝ → G)
  (hmul : ∀ s t, u (s + t) = u s * u t)

/-- The subgroup traced out by a one-parameter group, before taking its closure. -/
def oneParameterRange : Subgroup G :=
  (MonoidHom.mk' (fun t : Multiplicative ℝ ↦ u t.toAdd)
    (fun s t ↦ hmul s.toAdd t.toAdd)).range

@[simp] theorem mem_oneParameterRange {g : G} :
    g ∈ oneParameterRange u hmul ↔ ∃ t, u t = g := by
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.toAdd, ht⟩, fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

/-- The image subgroup has the same underlying set as the trajectory in the group. -/
@[simp, norm_cast] theorem coe_oneParameterRange :
    (oneParameterRange u hmul : Set G) = range u := by
  ext g
  exact mem_oneParameterRange u hmul

/-- Each value of the one-parameter group lies in its image subgroup. -/
theorem mem_oneParameterRange_self (t : ℝ) : u t ∈ oneParameterRange u hmul :=
  (mem_oneParameterRange u hmul).mpr ⟨t, rfl⟩

include hmul in
/-- The time-one element raised to the power `n` gives the element at time `n`. -/
theorem oneParameter_pow_eq_natCast (n : ℕ) : u 1 ^ n = u n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    exact mul_left_cancel (a := u 0) (by rw [← hmul, add_zero, mul_one])
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, hmul]

end Subgroup

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit of the image subgroup is the range of the trajectory. -/
theorem orbit_oneParameterRange (u : ℝ → G)
    (hmul : ∀ s t, u (s + t) = u s * u t) (x : X) :
    orbit (Subgroup.oneParameterRange u hmul) x = range (fun t ↦ u t • x) := by
  ext y
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨t, rfl⟩ := (Subgroup.mem_oneParameterRange u hmul).mp hg
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨u t, Subgroup.mem_oneParameterRange_self u hmul t⟩, rfl⟩

end TauCeti
