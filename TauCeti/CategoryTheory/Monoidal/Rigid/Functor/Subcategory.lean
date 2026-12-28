/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory

/-!
# Full monoidal subcategories, essential images and duals

Let `P` be a monoidal property of the objects of a rigid category. If `P` is closed under duals, the
full subcategory on `P` has the duals of the ambient category. Here we show that the comparisons
between the image of a dual under the inclusion `P.ι` and the dual of the image are identities. We
also show that the objects in the essential image of a strong monoidal functor on a rigid category
are dualizable.

## Main results

* `CategoryTheory.ObjectProperty.ι_mapRightDualIso`: the comparison for right duals.
* `CategoryTheory.ObjectProperty.ι_mapLeftDualIso`: the comparison for left duals.
* `CategoryTheory.Functor.nonempty_hasRightDual_of_essImage`: the objects in the essential image.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal]

-- In both statements, the comparison and the identity have the same type only by `rightDual_obj`
-- or `leftDual_obj`, which hold by definition. In the proofs, the whiskered identity therefore has
-- the source `(Xᘁ).obj` or `(ᘁX).obj` instead of `X.objᘁ` or `ᘁX.obj`, and the lemmas on whiskered
-- identities do not rewrite it. So each proof first states the identity `h` with the ambient dual.

/-- For a property closed under right duals, the comparison between the image under the inclusion of
a right dual and the right dual of the image is the identity. -/
@[simp]
theorem ι_mapRightDualIso [RightRigidCategory C] [P.IsClosedUnderRightDuals]
    (X : P.FullSubcategory) : P.ι.mapRightDualIso X = Iso.refl X.objᘁ := by
  have h : 𝟙 X.objᘁ ▷ X.obj ≫ ε_ X.obj X.objᘁ = ε_ X.obj X.objᘁ := by
    rw [id_whiskerRight, Category.id_comp]
  refine Iso.ext (ExactPairing.rightHom_ext (X := X.obj) (Y := X.objᘁ) (Eq.trans ?_ h.symm))
  simpa only [ι_obj, ι_map, ι_μ, ι_η, Category.id_comp, Category.comp_id, tensorObj_obj,
    rightDual_obj, rightDual_evaluation_hom] using
    P.ι.mapRightDualIso_hom_whiskerRight_evaluation X

/-- For a property closed under left duals, the comparison between the image under the inclusion of
a left dual and the left dual of the image is the identity. -/
@[simp]
theorem ι_mapLeftDualIso [LeftRigidCategory C] [P.IsClosedUnderLeftDuals]
    (X : P.FullSubcategory) : P.ι.mapLeftDualIso X = Iso.refl (ᘁX.obj) := by
  have h : X.obj ◁ 𝟙 (ᘁX.obj) ≫ ε_ (ᘁX.obj) X.obj = ε_ (ᘁX.obj) X.obj := by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine Iso.ext (ExactPairing.leftDualHom_ext (X := ᘁX.obj) (Y := X.obj) (Eq.trans ?_ h.symm))
  simpa only [ι_obj, ι_map, ι_μ, ι_η, Category.id_comp, Category.comp_id, tensorObj_obj,
    leftDual_obj, leftDual_evaluation_hom] using
    P.ι.whiskerLeft_mapLeftDualIso_hom_evaluation X

end CategoryTheory.ObjectProperty

/-- Let `F` be a strong monoidal functor on a category with right duals. Then every object in the
essential image of `F` has a right dual. -/
theorem CategoryTheory.Functor.nonempty_hasRightDual_of_essImage {C D : Type*} [Category* C]
    [Category* D] [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] (F : C ⥤ D)
    [F.Monoidal] {Y : D} (hY : F.essImage Y) : Nonempty (HasRightDual Y) := by
  obtain ⟨X, ⟨e⟩⟩ := hY
  let := F.mapExactPairing X Xᘁ
  exact ⟨{ rightDual := F.obj Xᘁ, exact := exactPairingCongrLeft e.symm }⟩
