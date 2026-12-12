/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Saturations under group actions

For a monoid `G` acting on `X`, the saturation of a set `A ⊆ X` is `(univ : Set G) • A`, the union
of the orbits of its points. A map that is invariant under the action is constant on orbits, so it
cannot tell a set from its saturation. For a group, a point lies in the saturation exactly when
some translate of it lies in `A`, and the saturation is invariant.

## Main results

* `Set.image_univ_smul_of_forall_apply_smul_eq`: the image of the saturation `G • A` under an
  invariant map is the image of `A`.
* `Set.mem_univ_smul_iff`: for a group, `x ∈ G • A` exactly when `g • x ∈ A` for some `g`.
* `Set.smul_mem_univ_smul_iff`: for a group, the saturation `G • A` is invariant.
-/

public section

open scoped Pointwise

namespace Set

/-- The image of the saturation `G • A` under an invariant map is the image of `A`. -/
theorem image_univ_smul_of_forall_apply_smul_eq {G X Z : Type*} [Monoid G] [MulAction G X]
    {φ : X → Z} (hφ : ∀ (g : G) x, φ (g • x) = φ x) (A : Set X) :
    φ '' ((univ : Set G) • A) = φ '' A := by
  refine subset_antisymm ?_ (image_mono fun a ha ↦ ⟨1, mem_univ _, a, ha, one_smul G a⟩)
  rintro _ ⟨_, ⟨g, -, a, ha, rfl⟩, rfl⟩
  exact ⟨a, ha, (hφ g a).symm⟩

section Group

variable {G X : Type*} [Group G] [MulAction G X] {A : Set X} {x : X}

/-- For a group action, a point lies in the saturation `G • A` exactly when some translate of it
lies in `A`. -/
theorem mem_univ_smul_iff : x ∈ (univ : Set G) • A ↔ ∃ g : G, g • x ∈ A :=
  ⟨fun ⟨g, _, a, ha, hga⟩ ↦ ⟨g⁻¹, by rwa [← hga, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, mem_univ _, g • x, hg, inv_smul_smul g x⟩⟩

/-- For a group action, the saturation `G • A` is invariant: `g • x` lies in it exactly when `x`
does. -/
@[simp]
theorem smul_mem_univ_smul_iff (g : G) : g • x ∈ (univ : Set G) • A ↔ x ∈ (univ : Set G) • A := by
  rw [mem_univ_smul_iff, mem_univ_smul_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rwa [mul_smul]⟩,
    fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by rwa [smul_smul, inv_mul_cancel_right]⟩⟩

end Group

end Set
