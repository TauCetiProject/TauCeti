/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal

/-!
# Pivotal structures that extend along a functor

Let `F : C ⥤ D` be a strong monoidal functor from a pivotal category to a right rigid category. Let
`τ` be a transformation from the identity of `D` to the double right dual. If `τ` agrees with the
image of the pivotal structure of `C` at the objects `F.obj X`, up to the comparison
`F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ`, then the restriction of `τ` to `C` is monoidal.

This is a step in the construction of the pivotal structures of `Karoubi C` and `Mat_ C`. For the
embeddings `F = toKaroubi C` and `F = Mat_.embedding C` there are separate criteria,
`CategoryTheory.NatTrans.isMonoidal_whiskerLeft_toKaroubi_iff` and
`CategoryTheory.NatTrans.isMonoidal_whiskerLeft_embedding_iff`, by which a transformation is
monoidal if its restriction is. They are applied to the natural isomorphisms constructed in
`Envelope/Karoubi/Pivotal.lean` and `Envelope/Mat/Pivotal.lean`.

## Main results

* `CategoryTheory.Functor.isMonoidal_whiskerLeft_of_app_obj`: the restriction of `τ` is monoidal.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [RightRigidCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A transformation from the identity to the double right dual is monoidal after restriction along
`F`, if at the objects `F.obj X` it is the image of the pivotal isomorphism of `X`, followed by the
comparison `F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ`. -/
theorem isMonoidal_whiskerLeft_of_app_obj (τ : 𝟭 D ⟶ doubleRightDualFunctor D)
    (h : ∀ X : C, τ.app (F.obj X) =
      F.map (pivotalIsoApp X).hom ≫ (F.mapDoubleRightDualIso X).hom) :
    NatTrans.IsMonoidal (whiskerLeft F τ) := by
  let σ : F ⋙ 𝟭 D ≅ F ⋙ doubleRightDualFunctor D :=
    F.rightUnitor ≪≫ F.leftUnitor.symm ≪≫ isoWhiskerRight PivotalCategory.pivotalIso F ≪≫
      F.mapDoubleRightDualNatIso
  have hσ : NatTrans.IsMonoidal σ.hom := by
    dsimp only [σ, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom]
    infer_instance
  have e : whiskerLeft F τ = σ.hom := by
    ext X
    simp only [σ, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom, NatTrans.comp_app,
      rightUnitor_hom_app, leftUnitor_inv_app, whiskerRight_app, whiskerLeft_app,
      pivotalIso_hom_app, mapDoubleRightDualNatIso_hom_app]
    -- The two identities are those of `F.obj X`, up to unfolding the composites with `𝟭`.
    exact (h X).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
  rwa [e]

end CategoryTheory.Functor
