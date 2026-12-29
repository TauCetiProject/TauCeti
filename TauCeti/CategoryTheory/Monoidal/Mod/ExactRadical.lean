/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ExactRadical
public import TauCeti.CategoryTheory.Monoidal.Mod.Abelian
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Projective
import TauCeti.CategoryTheory.Monoidal.Action.Colimits
import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid

/-!
# Radical detection for exact native right modules

The radical vanishing theorem for exact actions applies to the full subcategory of free
right modules on projective objects. This is the vanishing test in equation (6.1) of
Coulembier, Stroiński and Zorman, *Simple algebras and exact module categories*,
Theorem 6.16, arXiv:2501.06629.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite MonoidalLeftAction TauCeti

namespace CategoryTheory.Mod

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

attribute [local instance] rightModLeftAction

/-- A native right-module morphism is zero if a projective actor epimorphic onto the unit
sends it into the ordinary radical of projective right modules. -/
theorem rightModule_action_mem_jacobsonRadical_iff_eq_zero_of_epi_unit
    [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
    [IsExactModule C (Mod Cᴹᵒᵖ (mop A))]
    (U : C) [Projective U] (π : U ⟶ 𝟙_ C) [Epi π]
    {M N : Mod Cᴹᵒᵖ (mop A)} (f : M ⟶ N) :
    (IsExactModule.projectiveAction U).map f ∈ jacobsonRadical _ _ ↔ f = 0 := by
  let : PreservesFiniteColimits (actionLeft Cᴹᵒᵖ (mop A)) := ⟨fun _ _ ↦ inferInstance⟩
  let := abelianOfPreservesFiniteColimits (A := mop A) (D := Cᴹᵒᵖ)
  let (X : Mod Cᴹᵒᵖ (mop A)) := preservesEpimorphisms_actionRight X
  exact IsExactModule.action_mem_jacobsonRadical_iff_eq_zero_of_epi_unit U π f

/-- If all projective actors carry a free-on-projective arrow into the radical of that
full subcategory, then the arrow vanishes. -/
theorem _root_.Quiver.Hom.eq_zero_of_forall_freeOnProjective_action_mem_jacobsonRadical
    [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [EnoughProjectives C]
    [IsExactModule C (Mod Cᴹᵒᵖ (mop A))]
    {M N : (freeOnProjective (A := A)).FullSubcategory} (f : M ⟶ N)
    (h : ∀ (U : C) [Projective U], (freeOnProjectiveAction U).map f ∈ jacobsonRadical _ _) :
    f = 0 := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.zero_hom]
  let U := Projective.over (𝟙_ C)
  apply (rightModule_action_mem_jacobsonRadical_iff_eq_zero_of_epi_unit U (Projective.π (𝟙_ C)) f.hom).mp
  apply ((isProjective _).ι.map_mem_jacobsonRadical_iff
    ((IsExactModule.projectiveAction U).map f.hom)).mp
  -- Both inclusions take the lifted morphism to the same native acted morphism.
  change U ⊴ₗ f.hom ∈ jacobsonRadical (U ⊙ₗ M.obj) (U ⊙ₗ N.obj)
  exact (freeOnProjective (A := A)).ι.map_mem_jacobsonRadical (h U)

end CategoryTheory.Mod
