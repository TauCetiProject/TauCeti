/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Extending a prescribed value along a group orbit

A value at a point extends equivariantly along its orbit when its stabilizer contains
the stabilizer of the point. A global fixed point supplies the value elsewhere.
-/

public section

namespace MulAction

/-- Extend a value equivariantly along an orbit and use a fixed value off the orbit. -/
theorem exists_equivariant_of_stabilizer {G X Y : Type*} [Group G] [MulAction G X]
    [MulAction G Y] (x : X) (y z : Y) (hy : stabilizer G x ≤ stabilizer G y)
    (hz : ∀ g : G, g • z = z) :
    ∃ f : X → Y, f x = y ∧ (∀ (g : G) a, f (g • a) = g • f a) ∧
      ∀ a ∉ orbit G x, f a = z := by
  classical
  let f (a : X) := if h : a ∈ orbit G x then h.choose • y else z
  have act (g : G) : f (g • x) = g • y := by
    have h := mem_orbit x g
    have hs : h.choose • x = g • x := h.choose_spec
    simp only [f, dite_eq_left h]
    have hfix : g⁻¹ * h.choose ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, hs, inv_smul_smul]
    have he := mem_stabilizer_iff.mp (hy hfix)
    rwa [mul_smul, inv_smul_eq_iff] at he
  have off (a : X) (ha : a ∉ orbit G x) : f a = z := dite_eq_right ha
  refine ⟨f, by simpa using act 1, ?_, off⟩
  intro g a
  by_cases ha : a ∈ orbit G x
  · obtain ⟨b, rfl⟩ := ha
    rw [← mul_smul, act, act, mul_smul]
  · have hga : g • a ∉ orbit G x := fun h ↦
      ha (by simpa using mem_orbit_of_mem_orbit g⁻¹ h)
    rw [off _ hga, off _ ha, hz]

end MulAction
