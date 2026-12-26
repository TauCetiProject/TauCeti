/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The orbits of the kernel of a homomorphism

The fibres of a group homomorphism `f : G →* H` are the orbits of its kernel, acting on `G` by left
multiplication. So a quotient map that is a homomorphism identifies its target with the orbit space
`MulAction.orbitRel.Quotient f.ker G` (`Topology.IsQuotientMap.orbitRelQuotientHomeomorph`).

## Main results

* `MonoidHom.map_eq_map_iff_mem_orbit_ker`, `AddMonoidHom.map_eq_map_iff_mem_orbit_ker`: two
  elements have the same image exactly when they lie in one orbit of the kernel.
-/

public section

/-- Two elements have the same image under a group homomorphism exactly when they lie in one orbit
of its kernel, acting by left multiplication. -/
@[to_additive /-- Two elements have the same image under a homomorphism of additive groups exactly
when they lie in one orbit of its kernel, acting by translation. -/]
theorem MonoidHom.map_eq_map_iff_mem_orbit_ker {G H : Type*} [Group G] [MulOneClass H]
    (f : G →* H) {x y : G} : f x = f y ↔ x ∈ MulAction.orbit f.ker y := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · intro h
    refine ⟨⟨x * y⁻¹, ?_⟩, by rw [Subgroup.smul_def, smul_eq_mul, inv_mul_cancel_right]⟩
    rw [MonoidHom.mem_ker, map_mul, h, ← map_mul, mul_inv_cancel, map_one]
  · rintro ⟨k, rfl⟩
    rw [Subgroup.smul_def, smul_eq_mul, map_mul, MonoidHom.mem_ker.1 k.property, one_mul]
