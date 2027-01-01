/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The adjunction between functors on sheaves given by adjoint coefficient functors

Let `G : A ⥤ B` be left adjoint to `F : B ⥤ A`. If both functors send sheaves on a site `(C, J)` to
sheaves, then `sheafCompose J G` is left adjoint to `sheafCompose J F`
(`CategoryTheory.Sheaf.sheafComposeAdjunction`), with unit and counit computed on sections.
Mathlib's `CategoryTheory.Sheaf.adjunction` does not assume that `G` sends sheaves to sheaves, and
so needs sheafification with values in `B`.

The condition on `F` holds automatically, since right adjoints preserve limits. So
`sheafCompose J G` is a left adjoint if `G` is a left adjoint which sends sheaves to sheaves
(`CategoryTheory.Sheaf.isLeftAdjoint_sheafCompose`).
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A B : Type*} [Category* A]
  [Category* B] {G : A ⥤ B} {F : B ⥤ A}

namespace Sheaf

variable [J.HasSheafCompose G] [J.HasSheafCompose F] (adj : G ⊣ F)

/-- An adjunction `G ⊣ F` between coefficient categories, whose two functors send sheaves to
sheaves, induces an adjunction between the functors on sheaves given by composition with `G` and
with `F`. -/
noncomputable def sheafComposeAdjunction : sheafCompose J G ⊣ sheafCompose J F :=
  (adj.whiskerRight Cᵒᵖ).restrictFullyFaithful (fullyFaithfulSheafToPresheaf J _)
    (fullyFaithfulSheafToPresheaf J _) (Iso.refl _) (Iso.refl _)

/-- The unit of `sheafComposeAdjunction` is the unit of the coefficient adjunction on sections. -/
@[simp]
lemma sheafComposeAdjunction_unit_app_hom (P : Sheaf J A) :
    ((sheafComposeAdjunction J adj).unit.app P).hom = (adj.whiskerRight Cᵒᵖ).unit.app P.obj := by
  rw [← ObjectProperty.ι_map]
  rw [sheafComposeAdjunction, Adjunction.map_restrictFullyFaithful_unit_app]
  simp

/-- The counit of `sheafComposeAdjunction` is the counit of the coefficient adjunction on
sections. -/
@[simp]
lemma sheafComposeAdjunction_counit_app_hom (P : Sheaf J B) :
    ((sheafComposeAdjunction J adj).counit.app P).hom =
      (adj.whiskerRight Cᵒᵖ).counit.app P.obj := by
  rw [← ObjectProperty.ι_map]
  rw [sheafComposeAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
  simp

/-- If a left adjoint functor `G` between coefficient categories sends sheaves to sheaves, then
composition with `G` is a left adjoint functor on sheaves. -/
instance isLeftAdjoint_sheafCompose [G.IsLeftAdjoint] : (sheafCompose J G).IsLeftAdjoint :=
  (sheafComposeAdjunction J (Adjunction.ofIsLeftAdjoint G)).isLeftAdjoint

end Sheaf

end CategoryTheory
