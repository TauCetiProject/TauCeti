/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Infima over orbits

Let `G` act on `X`, and let `d : X → X → L` take values in a complete lattice. If `g` preserves the
values `d y a` for `a` in an orbit, then `g • y` and `y` have the same infimum of `d` over this
orbit (`MulAction.iInf_orbit_smul`). When `d` is a distance preserved by the action, this says that
the distance to an orbit is invariant. No metric structure is needed, so `d` need not be symmetric
or satisfy the triangle inequality.
-/

public section

namespace MulAction

/-- If `d (g • y) (g • a) = d y a` for every `a` in the orbit of `φ`, then `g • y` and `y` have the
same infimum of `d` over this orbit. For an invariant distance `d`, the distance to an orbit is
invariant. -/
@[to_additive /-- If `d (g +ᵥ y) (g +ᵥ a) = d y a` for every `a` in the orbit of `φ`, then `g +ᵥ y`
and `y` have the same infimum of `d` over this orbit. For an invariant distance `d`, the distance to
an orbit is invariant. -/]
theorem iInf_orbit_smul {G X L : Type*} [Group G] [MulAction G X] [CompleteLattice L]
    {d : X → X → L} {g : G} {y φ : X} (hd : ∀ a ∈ orbit G φ, d (g • y) (g • a) = d y a) :
    (⨅ a ∈ orbit G φ, d (g • y) a) = ⨅ a ∈ orbit G φ, d y a := by
  simp only [orbit, iInf_range]
  refine (Equiv.iInf_congr (Equiv.mulLeft g) fun h ↦ ?_).symm
  simpa only [Equiv.coe_mulLeft, mul_smul] using hd _ (mem_orbit φ h)

end MulAction
