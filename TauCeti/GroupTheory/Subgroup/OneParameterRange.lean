/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The image of a one-parameter group

`TauCeti.oneParameterRange` is the image of an additive-to-multiplicative map on
the real numbers. Its orbits are exactly the ranges of the corresponding trajectories.
-/

public section

open Set MulAction

variable {G : Type*} [Group G] (u : ℝ → G)
  (hmul : ∀ s t, u (s + t) = u s * u t)

namespace TauCeti

/-- The homomorphism associated to the law `u (s + t) = u s * u t`. -/
def oneParameterHom : Multiplicative ℝ →* G :=
  MonoidHom.mk' (fun t : Multiplicative ℝ ↦ u t.toAdd) fun s t ↦ hmul s.toAdd t.toAdd

@[simp] theorem oneParameterHom_apply (t : Multiplicative ℝ) :
    oneParameterHom u hmul t = u t.toAdd := by
  rw [oneParameterHom, MonoidHom.mk'_apply]

include hmul in
/-- The natural powers of the time-one map are the maps at natural times. -/
theorem apply_one_pow_eq_apply_natCast (n : ℕ) : u 1 ^ n = u n := by
  simpa [toAdd_pow, nsmul_eq_mul] using
    (map_pow (oneParameterHom u hmul) (Multiplicative.ofAdd 1) n).symm

/-- The subgroup traced out by a one-parameter group, before taking its closure. -/
def oneParameterRange : Subgroup G :=
  (oneParameterHom u hmul).range

@[simp] theorem mem_oneParameterRange {g : G} :
    g ∈ oneParameterRange u hmul ↔ ∃ t, u t = g := by
  simp only [oneParameterRange, MonoidHom.mem_range, oneParameterHom_apply]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.toAdd, ht⟩, fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

/-- The image subgroup has the same underlying set as the trajectory in the group. -/
@[simp, norm_cast] theorem coe_oneParameterRange :
    (oneParameterRange u hmul : Set G) = range u := by
  ext g
  exact mem_oneParameterRange u hmul

/-- Each value of the one-parameter group lies in its image subgroup. -/
theorem mem_oneParameterRange_self (t : ℝ) : u t ∈ oneParameterRange u hmul :=
  (mem_oneParameterRange u hmul).mpr ⟨t, rfl⟩

variable {X : Type*} [MulAction G X]

/-- The orbit of the image subgroup is the range of the trajectory. -/
@[simp] theorem orbit_oneParameterRange (x : X) :
    orbit (TauCeti.oneParameterRange u hmul) x = range (fun t ↦ u t • x) := by
  ext y
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨t, rfl⟩ := (TauCeti.mem_oneParameterRange u hmul).mp hg
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨u t, TauCeti.mem_oneParameterRange_self u hmul t⟩, rfl⟩

/-- A second action of the flow shifts the time of the first action. -/
theorem smul_smul_eq_add {u : ℝ → G} (hmul : ∀ s t, u (s + t) = u s * u t)
    (s t : ℝ) (x : X) : u s • u t • x = u (t + s) • x := by
  rw [add_comm, hmul, mul_smul]

/-- A return to the starting point gives a period of the entire trajectory. -/
theorem periodic_smul_of_return {u : ℝ → G} {p : ℝ} {x : X}
    (hmul : ∀ s t, u (s + t) = u s * u t) (hx : u p • x = x) :
    Function.Periodic (fun t ↦ u t • x) p := by
  intro t
  change u (t + p) • x = u t • x
  rw [add_comm, ← smul_smul_eq_add hmul, hx]

end TauCeti
