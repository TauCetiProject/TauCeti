/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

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
  have hfac : Function.FactorsThrough (fun g : G ↦ g • y) (· • x) := fun g h he ↦
    (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer y g h).mpr
      (hy ((TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer x g h).mp he))
  let f := Function.extend (fun g : G ↦ g • x) (· • y) (fun _ ↦ z)
  have act (g : G) : f (g • x) = g • y := hfac.extend_apply _ g
  have off (a : X) (ha : a ∉ orbit G x) : f a = z :=
    Function.extend_apply' _ _ _ (mt mem_orbit_iff.mpr ha)
  refine ⟨f, by simpa using act 1, ?_, off⟩
  intro g a
  by_cases ha : a ∈ orbit G x
  · obtain ⟨b, rfl⟩ := ha
    rw [← mul_smul, act, act, mul_smul]
  · have hga : g • a ∉ orbit G x := fun h ↦
      ha (by simpa using mem_orbit_of_mem_orbit g⁻¹ h)
    rw [off _ hga, off _ ha, hz]

end MulAction
