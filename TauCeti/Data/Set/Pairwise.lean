/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Pairwise relations on images of sets

* `Set.pairwise_image_of_refl`: for a reflexive relation, the image of a set under any map is
  pairwise related exactly when the set is pairwise related along the map. Unlike
  `Set.InjOn.pairwise_image`, this needs no injectivity: two points with the same image are
  related along the map by reflexivity.
* `Pairwise.injective_apply_of_disjoint_range`: maps with pairwise disjoint ranges, evaluated at
  any family of points, take pairwise distinct values.
-/

public section

open Function

namespace Set

variable {ι α : Type*} {r : α → α → Prop} {f : ι → α}

/-- For a reflexive relation, the image of a set under any map is pairwise related exactly when
the set is pairwise related along the map. See also `Set.InjOn.pairwise_image`. -/
theorem pairwise_image_of_refl [Std.Refl r] (s : Set ι) :
    (f '' s).Pairwise r ↔ s.Pairwise (r on f) :=
  ⟨fun h _ hx _ hy _ ↦ h.forall₂ (mem_image_of_mem f hx) (mem_image_of_mem f hy),
    Pairwise.image⟩

end Set

/-- **Maps with pairwise disjoint ranges take distinct values.** If the maps `γ i` have pairwise
disjoint ranges, then for every family of points `x`, the values `γ i (x i)` are pairwise
distinct: for curves with pairwise disjoint images, one point on each curve gives a tuple of
distinct points. -/
theorem Pairwise.injective_apply_of_disjoint_range {ι X Y : Type*} {γ : ι → X → Y}
    (h : Pairwise (Disjoint on fun i ↦ Set.range (γ i))) (x : ι → X) :
    Injective fun i ↦ γ i (x i) := fun i j hij ↦ by
  by_contra hne
  exact Set.disjoint_left.1 (h hne) (Set.mem_range_self (x i)) ⟨x j, hij.symm⟩
