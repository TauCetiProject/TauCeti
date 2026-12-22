/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Functions constant on left cosets

Let `q` be constant on each coset `x * U`. Right multiplication by the inverse
of an element of `U` preserves the value of `q`. Each value on `W * U` occurs on `W`.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable {G Y : Type*} [Group G] {U : Subgroup G} {q : G → Y}

/-- If `q` is constant on left cosets of `U`, each value on `W * U` occurs on `W`. -/
theorem mem_image_of_mem_mul_of_coset_invariant
    (hs : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y) {W : Set G}
    {a : G} (ha : a ∈ W * (U : Set G)) : q a ∈ q '' W := by
  obtain ⟨w, hw, v, hv, rfl⟩ := ha
  exact ⟨w, hw, hs _ _ (by rw [inv_mul_cancel_left]; exact hv)⟩

/-- A function constant on left cosets of `U` has the same value at `a * v⁻¹`
as at `a` for each `v ∈ U`. -/
theorem apply_mul_inv_eq_of_coset_invariant
    (hs : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y)
    (a : G) (v : U) : q (a * v.val⁻¹) = q a := by
  symm
  exact hs _ _ (by rw [inv_mul_cancel_left]; exact U.inv_mem v.property)

end TauCeti
