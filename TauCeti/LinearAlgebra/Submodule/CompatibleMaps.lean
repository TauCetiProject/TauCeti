/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Restricting compatible maps to submodules

For submodules `p` and `q`, restricting an ambient map carrying `p` into `q` gives
a map from `p` to `q`. We bundle Mathlib's `LinearMap.restrict` as a linear map
on `Submodule.compatibleMaps`, parallel to `Submodule.mapQLinear` for quotients.
This lets linear families of operators act on invariant submodules.
-/

public section

namespace Submodule

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] (p : Submodule R M) (q : Submodule R N)

/-- Restriction to submodules, linear in the compatible ambient map. -/
def restrictLinear : p.compatibleMaps q →ₗ[R] p →ₗ[R] q where
  toFun f := f.val.restrict fun _ hx ↦ (mem_compatibleMaps p q).mp f.property hx
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- The restricted map agrees with the ambient map on the source submodule. -/
@[simp]
theorem coe_restrictLinear_apply (f : p.compatibleMaps q) (x : p) :
    (p.restrictLinear q f x : N) = f.val x :=
  (rfl)

/-- The commuting square with the two inclusions characterizes restriction. -/
theorem eq_restrictLinear_iff (f : p.compatibleMaps q) (g : p →ₗ[R] q) :
    g = p.restrictLinear q f ↔ q.subtype ∘ₗ g = f.val ∘ₗ p.subtype := by
  constructor
  · rintro rfl
    ext
    simp
  · intro h
    ext x
    simpa using LinearMap.congr_fun h x

/-- Restricting the identity gives the identity. -/
@[simp]
theorem restrictLinear_one :
    p.restrictLinear p ⟨1, p.one_mem_compatibleMaps⟩ = 1 := by
  ext
  simp

/-- Restriction of compatible maps preserves composition. -/
@[simp]
theorem restrictLinear_comp (r : Submodule R P)
    (f : p.compatibleMaps q) (g : q.compatibleMaps r) :
    p.restrictLinear r ⟨g.val ∘ₗ f.val, comp_mem_compatibleMaps f.property g.property⟩ =
      q.restrictLinear r g ∘ₗ p.restrictLinear q f := by
  ext
  simp

end Submodule
