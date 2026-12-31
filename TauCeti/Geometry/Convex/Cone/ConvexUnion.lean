/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Families of pointed cones with convex union

A union of pointed cones need not be closed under addition: the union of the rays of `e₁` and `e₂`
does not contain `e₁ + e₂`. If the union of a family of pointed cones is convex, however, it is
closed under addition, since `x + y` is twice the midpoint of `x` and `y` and each cone is closed
under positive scaling. This is the form in which the support of a fan with convex support is
closed under addition.

## Main declarations

* `PointedCone.exists_add_mem_of_convex_biUnion`: if the union of a family of pointed cones is
  convex, then the sum of two points of the union lies in some member of the family.
-/

public section

namespace PointedCone

variable {𝕜 V : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommMonoid V]
  [Module 𝕜 V] {C : Set (PointedCone 𝕜 V)}

/-- If the union of a family `C` of pointed cones is convex, then the sum of two points of the
union lies in some member of `C`. -/
theorem exists_add_mem_of_convex_biUnion (hconv : Convex 𝕜 (⋃ σ ∈ C, (σ : Set V))) {x y : V}
    (hx : ∃ σ ∈ C, x ∈ σ) (hy : ∃ σ ∈ C, y ∈ σ) : ∃ σ ∈ C, x + y ∈ σ := by
  obtain ⟨σx, hσx, hx⟩ := hx
  obtain ⟨σy, hσy, hy⟩ := hy
  have hmid := hconv (Set.mem_iUnion₂.2 ⟨σx, hσx, hx⟩) (Set.mem_iUnion₂.2 ⟨σy, hσy, hy⟩)
    (one_div_nonneg.2 zero_le_two) (one_div_nonneg.2 zero_le_two) (add_halves 1)
  obtain ⟨σ, hσ, hmid⟩ := Set.mem_iUnion₂.1 hmid
  refine ⟨σ, hσ, ?_⟩
  have h2 := σ.smul_mem (zero_le_two : (0 : 𝕜) ≤ 2) hmid
  rwa [smul_add, smul_smul, smul_smul, mul_one_div_cancel two_ne_zero, one_smul, one_smul] at h2

end PointedCone
