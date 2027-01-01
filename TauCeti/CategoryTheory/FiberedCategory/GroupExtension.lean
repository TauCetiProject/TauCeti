/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# The strict fibre of a group extension

A group extension `1 → N → E → G → 1` gives functors `SingleObj N ⥤ SingleObj E ⥤ SingleObj G`
between categories with one object. Their composite is constant, and the induced functor from
`SingleObj N` to the strict fibre of `SingleObj E ⥤ SingleObj G` is an equivalence of categories.
The functor `SingleObj E ⥤ SingleObj G` is an isofibration by
`MonoidHom.isIsofibration_toFunctor`, in
`TauCeti.CategoryTheory.FiberedCategory.Isofibration.Examples`.

## Main results

* `GroupExtension.inl_toFunctor_comp_rightHom_toFunctor`: the composite functor is constant.
* `GroupExtension.isEquivalence_inducedFunctor_inl`: the kernel of a group extension is equivalent
  to the strict fibre.
-/

public section

open CategoryTheory

namespace GroupExtension

variable {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G)

/-- The composite `SingleObj N ⥤ SingleObj E ⥤ SingleObj G` of a group extension is constant. -/
theorem inl_toFunctor_comp_rightHom_toFunctor :
    S.inl.toFunctor ⋙ S.rightHom.toFunctor =
      (Functor.const (SingleObj N)).obj (SingleObj.star G) :=
  -- By definition, the functor of the trivial homomorphism is constant.
  (MonoidHom.comp_toFunctor _ _).symm.trans (congrArg MonoidHom.toFunctor S.rightHom_comp_inl)

/-- The kernel of a group extension, as a category with one object, is equivalent to the strict
fibre of `SingleObj E ⥤ SingleObj G`. -/
instance isEquivalence_inducedFunctor_inl :
    (Functor.Fiber.inducedFunctor S.inl_toFunctor_comp_rightHom_toFunctor).IsEquivalence where
  -- By definition, the induced functor sends `n` to the morphism of the fibre given by `S.inl n`.
  faithful := ⟨fun {_ _ m n} h ↦ S.inl_injective (congrArg Functor.Fiber.fiberInclusion.map h)⟩
  full := ⟨fun {X Y} f ↦ by
    -- A morphism of the strict fibre is an element of `E` which lies over `1`.
    obtain ⟨n, hn⟩ : (Functor.Fiber.fiberInclusion.map f : E) ∈ S.inl.range := by
      have h : 𝟙 (SingleObj.star G) = S.rightHom (Functor.Fiber.fiberInclusion.map f) := by
        simpa using IsHomLift.fac S.rightHom.toFunctor (𝟙 (SingleObj.star G))
          (Functor.Fiber.fiberInclusion.map f)
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← h, SingleObj.id_as_one]
    exact ⟨n, Functor.Fiber.hom_ext hn⟩⟩
  essSurj := ⟨fun x ↦ ⟨SingleObj.star N,
    ⟨eqToIso (Functor.Fiber.fiberInclusion_obj_inj (Subsingleton.elim _ _))⟩⟩⟩

end GroupExtension
