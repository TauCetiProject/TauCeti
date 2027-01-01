/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal

/-!
# The pivotal isomorphism transported along a strong monoidal functor

Let `F : C ⥤ D` be a strong monoidal functor from a right rigid category to a pivotal category.
The pivotal isomorphisms `F X ≅ (F X)ᘁᘁ` of `D`, followed by the inverses of the bidual comparisons
`F (Xᘁᘁ) ≅ (F X)ᘁᘁ`, form a monoidal natural isomorphism `𝟭 C ⋙ F ≅ doubleRightDualFunctor C ⋙ F`.
No pivotal structure on `C` is assumed.

## Main declarations

* `CategoryTheory.Functor.pivotalIsoComp`: the transported isomorphism, with components
  `CategoryTheory.Functor.pivotalIsoComp_hom_app` and inverse components
  `CategoryTheory.Functor.pivotalIsoComp_inv_app`.
* `CategoryTheory.Functor.isMonoidal_pivotalIsoComp_hom`: it is monoidal.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The pivotal structure of `D` at the values of `F`, followed by the inverse of the comparison
`F Xᘁᘁ ≅ (F X)ᘁᘁ`. -/
noncomputable def pivotalIsoComp : 𝟭 C ⋙ F ≅ doubleRightDualFunctor C ⋙ F :=
  F.leftUnitor ≪≫ F.rightUnitor.symm ≪≫ isoWhiskerLeft F PivotalCategory.pivotalIso ≪≫
    F.mapDoubleRightDualNatIso.symm

/-- The component of `F.pivotalIsoComp` at `X` is the pivotal isomorphism of `D` at `F.obj X`
followed by the inverse bidual comparison of `F`. -/
@[simp]
theorem pivotalIsoComp_hom_app (X : C) : F.pivotalIsoComp.hom.app X =
    (pivotalIsoApp (F.obj X)).hom ≫ (F.mapDoubleRightDualIso X).inv := by
  simp only [pivotalIsoComp, Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom, NatTrans.comp_app,
    leftUnitor_hom_app, rightUnitor_inv_app, whiskerLeft_app, pivotalIso_hom_app,
    mapDoubleRightDualNatIso_inv_app]
  -- The two identities are those of `(𝟭 C ⋙ F).obj X`, and the composites are at
  -- `(doubleRightDualFunctor D).obj (F.obj X)`. These objects are `F.obj X` and its double right
  -- dual only after unfolding the functors, so `rw` and `simp` do not close the goal.
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- The inverse component of `F.pivotalIsoComp` at `X` is the bidual comparison of `F` followed by
the inverse of the pivotal isomorphism of `D` at `F.obj X`. -/
@[simp]
theorem pivotalIsoComp_inv_app (X : C) : F.pivotalIsoComp.inv.app X =
    (F.mapDoubleRightDualIso X).hom ≫ (pivotalIsoApp (F.obj X)).inv :=
  (Iso.inv_eq_inv (F.pivotalIsoComp.app X)
    (pivotalIsoApp (F.obj X) ≪≫ (F.mapDoubleRightDualIso X).symm)).mpr (F.pivotalIsoComp_hom_app X)

/-- The transported pivotal isomorphism `F.pivotalIsoComp` is monoidal. -/
instance isMonoidal_pivotalIsoComp_hom : NatTrans.IsMonoidal F.pivotalIsoComp.hom := by
  dsimp only [pivotalIsoComp, Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom]
  infer_instance

end CategoryTheory.Functor
