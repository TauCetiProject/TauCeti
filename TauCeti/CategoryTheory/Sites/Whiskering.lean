/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.GlobalSections

public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# The functor induced on sheaves: global sections and sheaves of types

On a site with a terminal object, applying any functor `F` to global sections agrees with taking
global sections of the sheaf `sheafCompose J F` (`CategoryTheory.Sheaf.ΓCompIsoSheafComposeCompΓ`),
since both are the sections over the terminal object
(`CategoryTheory.Sheaf.ΓCompIsoSheafComposeCompΓ_hom_app`,
`CategoryTheory.Sheaf.ΓCompIsoSheafComposeCompΓ_hom_app_comp_ΓNatIsoSheafSections_hom_app`).

Applying a functor to types sectionwise turns a sheaf into a sheaf of types
(`CategoryTheory.Sheaf.isSheaf_obj_comp`).

Since limits of sheaves are computed on the underlying presheaves, `sheafCompose J F` preserves
the limits that `F` preserves (`CategoryTheory.Sheaf.preservesLimitsOfShape_sheafCompose`,
`CategoryTheory.Sheaf.preservesFiniteLimits_sheafCompose`).
-/

public section

universe w

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A B : Type*} [Category* A]
  [Category* B]

variable {J} in
/-- A sheaf with values in `A` becomes a sheaf of types, in the sense of `Presieve.IsSheaf`, after
applying sectionwise a functor `s : A ⥤ Type w` along which sheaves compose, such as the forgetful
functor of abelian groups. -/
theorem isSheaf_obj_comp (P : Sheaf J A) (s : A ⥤ Type w) [J.HasSheafCompose s] :
    Presieve.IsSheaf J (P.obj ⋙ s) :=
  (isSheaf_iff_isSheaf_of_type J _).1 ((sheafCompose J s).obj P).property

section Limits

variable {J} (F : A ⥤ B) [J.HasSheafCompose F] {I : Type*} [Category* I]

/-- Applying a functor `F` sectionwise to sheaves preserves the limits of the shapes that `F`
preserves, since limits of sheaves are computed on the underlying presheaves. -/
instance preservesLimitsOfShape_sheafCompose [HasLimitsOfShape I A]
    [PreservesLimitsOfShape I F] : PreservesLimitsOfShape I (sheafCompose J F) :=
  -- On underlying presheaves, `sheafCompose J F` is whiskering with `F`, which preserves the
  -- limits that `F` preserves, and `sheafToPresheaf J B` reflects them.
  have : PreservesLimitsOfShape I (sheafCompose J F ⋙ sheafToPresheaf J B) :=
    inferInstanceAs <| PreservesLimitsOfShape I
      (sheafToPresheaf J A ⋙ (Functor.whiskeringRight Cᵒᵖ A B).obj F)
  preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J B)

/-- Applying a left exact functor `F` sectionwise to sheaves is left exact. -/
instance preservesFiniteLimits_sheafCompose [HasFiniteLimits A]
    [PreservesFiniteLimits F] : PreservesFiniteLimits (sheafCompose J F) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

end Limits

variable (F : A ⥤ B) [J.HasSheafCompose F] [HasWeakSheafify J A] [HasWeakSheafify J B]
  [HasTerminal C] {T : C} (hT : IsTerminal T)

/-- On a site with a terminal object, applying a functor `F` to global sections agrees with taking
global sections of the sheaf obtained by applying `F` sectionwise. -/
noncomputable def ΓCompIsoSheafComposeCompΓ : Γ J A ⋙ F ≅ sheafCompose J F ⋙ Γ J B :=
  Functor.isoWhiskerRight (ΓNatIsoSheafSections J A hT) F ≪≫
    -- the sections over `T` of the sectionwise composite with `F` are `F` of the sections
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp) ≪≫
    Functor.isoWhiskerLeft (sheafCompose J F) (ΓNatIsoSheafSections J B hT).symm

/-- The comparison `ΓCompIsoSheafComposeCompΓ` is `F` applied to the identification of global
sections with sections over the terminal object `T`, followed by the inverse identification for
the sheaf `sheafCompose J F`. -/
lemma ΓCompIsoSheafComposeCompΓ_hom_app (G : Sheaf J A) :
    (ΓCompIsoSheafComposeCompΓ J F hT).hom.app G =
      F.map ((ΓNatIsoSheafSections J A hT).hom.app G) ≫
        (ΓNatIsoSheafSections J B hT).inv.app ((sheafCompose J F).obj G) := by
  dsimp only [ΓCompIsoSheafComposeCompΓ, Iso.trans_hom, NatTrans.comp_app]
  -- the middle comparison has identity components; its source and target functors agree with
  -- those of its neighbours only after unfolding, so its composite is split with `erw`
  erw [NatTrans.comp_app]
  simp only [NatIso.ofComponents_hom_app, Iso.refl_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  exact congrArg (F.map ((ΓNatIsoSheafSections J A hT).hom.app G) ≫ ·) (Category.id_comp _)

/-- Followed by the identification of the global sections of `sheafCompose J F` with its sections
over the terminal object `T`, the comparison `ΓCompIsoSheafComposeCompΓ` is `F` applied to the
identification of global sections with sections over `T`. -/
@[reassoc, elementwise nosimp]
lemma ΓCompIsoSheafComposeCompΓ_hom_app_comp_ΓNatIsoSheafSections_hom_app (G : Sheaf J A) :
    (ΓCompIsoSheafComposeCompΓ J F hT).hom.app G ≫
        (ΓNatIsoSheafSections J B hT).hom.app ((sheafCompose J F).obj G) =
      F.map ((ΓNatIsoSheafSections J A hT).hom.app G) := by
  rw [ΓCompIsoSheafComposeCompΓ_hom_app, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

end CategoryTheory.Sheaf
