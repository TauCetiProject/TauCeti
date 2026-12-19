/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The image of a one-parameter group

`TauCeti.oneParameterRange` is the image of a character `u : AddChar ℝ G`
of the additive group of real numbers. Each orbit is the range of its trajectory.
-/

public section

open Set MulAction

variable {G : Type*} [Group G] (u : AddChar ℝ G)

namespace TauCeti

/-- The subgroup traced out by a one-parameter group, before taking its closure. -/
def oneParameterRange : Subgroup G :=
  u.toMonoidHom.range

@[simp] theorem mem_oneParameterRange {g : G} :
    g ∈ oneParameterRange u ↔ ∃ t, u t = g := by
  simp only [oneParameterRange, MonoidHom.mem_range, AddChar.toMonoidHom_apply]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.toAdd, ht⟩, fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

/-- The image subgroup has the same underlying set as the trajectory in the group. -/
@[simp, norm_cast] theorem coe_oneParameterRange :
    (oneParameterRange u : Set G) = range u := by
  ext g
  exact mem_oneParameterRange u

/-- Each value of the one-parameter group lies in its image subgroup. -/
theorem mem_oneParameterRange_self (t : ℝ) : u t ∈ oneParameterRange u :=
  (mem_oneParameterRange u).mpr ⟨t, rfl⟩

variable {X : Type*} [MulAction G X]

/-- The orbit of the image subgroup is the range of the trajectory. -/
@[simp] theorem orbit_oneParameterRange (x : X) :
    orbit (TauCeti.oneParameterRange u) x = range (fun t ↦ u t • x) := by
  ext y
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨t, rfl⟩ := (TauCeti.mem_oneParameterRange u).mp hg
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨u t, TauCeti.mem_oneParameterRange_self u t⟩, rfl⟩

/-- A second action of the flow shifts the time of the first action. -/
theorem smul_smul_of_oneParameter
    (s t : ℝ) (x : X) : u s • u t • x = u (t + s) • x := by
  rw [add_comm, u.map_add_eq_mul, mul_smul]

/-- A return to the starting point gives a period of the entire trajectory. -/
theorem periodic_smul_of_return {p : ℝ} {x : X} (hx : u p • x = x) :
    Function.Periodic (fun t ↦ u t • x) p := by
  intro t
  dsimp only
  rw [add_comm, ← smul_smul_of_oneParameter u, hx]

end TauCeti
