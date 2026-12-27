/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.FullyFaithful
public import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Subcategory

/-!
# Full monoidal subcategories of pivotal categories

Let `P` be a property of the objects of a pivotal category `C` that holds for the unit and is closed
under tensor products. If the full subcategory on `P` is rigid, for any choice of duals, then it is
pivotal, and its inclusion is a pivotal functor. Its traces and dimensions are those of `C`, and it
is spherical if `C` is.

In a pivotal category, right and left duals are isomorphic, so a property of objects closed under
isomorphisms and right duals is closed under left duals, and conversely. If `P` is closed under
both, the full subcategory is rigid with the duals of `C`, and its pivotal isomorphism is that of
`C`.

The results on traces, dimensions and sphericality hold for every pivotal structure on the full
subcategory for which the inclusion is pivotal. For a symmetric category `C` with its canonical
pivotal structure `TauCeti.symmetricPivotalCategory`, they therefore also apply to the canonical
pivotal structure of the symmetric category `P.FullSubcategory`. For another pivotal structure on
`C`, the inclusion need not be pivotal for the canonical structure of `P.FullSubcategory`.

## Main definitions

* `CategoryTheory.ObjectProperty.fullPivotalSubcategory`: the full subcategory is pivotal.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderLeftDuals_of_pivotal`: closure under isomorphisms and
  right duals implies closure under left duals.
* `CategoryTheory.ObjectProperty.isClosedUnderRightDuals_of_pivotal`: closure under isomorphisms and
  left duals implies closure under right duals.
* `CategoryTheory.ObjectProperty.isPivotal_ι`: the inclusion is pivotal.
* `CategoryTheory.ObjectProperty.fullSphericalSubcategory`: the full subcategory of a spherical
  category is spherical.
* `CategoryTheory.ObjectProperty.leftTrace_hom`, `CategoryTheory.ObjectProperty.rightTrace_hom`,
  `CategoryTheory.ObjectProperty.trace_hom`: the traces are the ambient ones.
* `CategoryTheory.ObjectProperty.pivotalIsoApp_hom_hom`,
  `CategoryTheory.ObjectProperty.pivotalIsoApp_inv_hom`: for a property closed under duals, the
  pivotal isomorphism is the ambient one.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C)

/-- In a pivotal category, a property closed under isomorphisms and right duals is closed under left
duals, since `ᘁX ≅ Xᘁ`. -/
theorem isClosedUnderLeftDuals_of_pivotal [RigidCategory C] [PivotalCategory C]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderRightDuals] : P.IsClosedUnderLeftDuals where
  prop_leftDual hX := P.prop_of_iso (leftDualIsoRightDual _).symm (prop_rightDual hX)

/-- In a pivotal category, a property closed under isomorphisms and left duals is closed under right
duals, since `ᘁX ≅ Xᘁ`. -/
theorem isClosedUnderRightDuals_of_pivotal [RigidCategory C] [PivotalCategory C]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderLeftDuals] : P.IsClosedUnderRightDuals where
  prop_rightDual hX := P.prop_of_iso (leftDualIsoRightDual _) (prop_leftDual hX)

section Structure

variable [RigidCategory C] [PivotalCategory C] [P.IsMonoidal] [RigidCategory P.FullSubcategory]

/-- **A rigid full monoidal subcategory of a pivotal category is pivotal**, for any choice of duals
in the subcategory. The priority is low because a full monoidal subcategory of a symmetric category
`C` is symmetric, so it also has the canonical pivotal structure `TauCeti.symmetricPivotalCategory`,
which does not depend on the inclusion. If `C` has its canonical pivotal structure, the two
structures on the subcategory are equal. For another pivotal structure on `C` they can differ. -/
noncomputable instance (priority := low) fullPivotalSubcategory :
    PivotalCategory P.FullSubcategory :=
  P.ι.pivotalCategoryOfFullyFaithful

/-- The inclusion of a rigid full monoidal subcategory of a pivotal category is pivotal. -/
instance isPivotal_ι : P.ι.IsPivotal :=
  P.ι.isPivotal_pivotalCategoryOfFullyFaithful

end Structure

section Trace

variable [RigidCategory C] [PivotalCategory C] [P.IsMonoidal] [RigidCategory P.FullSubcategory]
  [PivotalCategory P.FullSubcategory] [P.ι.IsPivotal]

/-- **A rigid full monoidal subcategory of a spherical category is spherical**, for every pivotal
structure for which the inclusion is pivotal. -/
instance fullSphericalSubcategory [SphericalCategory C] : SphericalCategory P.FullSubcategory :=
  P.ι.sphericalCategory_of_faithful

variable {P}

/-- The left trace in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem leftTrace_hom {X : P.FullSubcategory} (f : X ⟶ X) :
    (leftTrace f).hom = leftTrace f.hom := by
  simpa only [ι_map, ι_obj, ι_ε, ι_η, Category.id_comp, Category.comp_id] using
    (P.ι.leftTrace_map f).symm

/-- The right trace in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem rightTrace_hom {X : P.FullSubcategory} (f : X ⟶ X) :
    (rightTrace f).hom = rightTrace f.hom := by
  simpa only [ι_map, ι_obj, ι_ε, ι_η, Category.id_comp, Category.comp_id] using
    (P.ι.rightTrace_map f).symm

/-- The left dimension in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem leftDim_hom (X : P.FullSubcategory) :
    (leftDim X).hom = leftDim X.obj := by
  simpa only [ι_map, ι_obj, ι_ε, ι_η, Category.id_comp, Category.comp_id] using
    (P.ι.leftDim_map X).symm

/-- The right dimension in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem rightDim_hom (X : P.FullSubcategory) :
    (rightDim X).hom = rightDim X.obj := by
  simpa only [ι_map, ι_obj, ι_ε, ι_η, Category.id_comp, Category.comp_id] using
    (P.ι.rightDim_map X).symm

/-- The trace in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem trace_hom [SphericalCategory C] {X : P.FullSubcategory} (f : X ⟶ X) :
    (trace f).hom = trace f.hom := by
  simpa only [ι_map, ι_obj, ι_ε, ι_η, Category.id_comp, Category.comp_id] using
    (P.ι.trace_map f).symm

/-- The quantum dimension in a full monoidal subcategory is the ambient one. -/
@[simp]
theorem quantumDim_hom [SphericalCategory C] (X : P.FullSubcategory) :
    (quantumDim X).hom = quantumDim X.obj := by
  simpa only [ι_map, ι_obj, ι_ε, ι_η, Category.id_comp, Category.comp_id] using
    (P.ι.quantumDim_map X).symm

end Trace

section Ambient

variable {P} [RigidCategory C] [PivotalCategory C] [P.IsMonoidal] [P.IsClosedUnderRightDuals]
  [P.IsClosedUnderLeftDuals] [PivotalCategory P.FullSubcategory] [P.ι.IsPivotal]

-- The next two lemmas are used before the subterms are simplified (`simp↓`). Otherwise
-- `Functor.pivotalIsoApp_pivotalCategoryOfFullyFaithful` first rewrites `pivotalIsoApp X`, for the
-- instance `fullPivotalSubcategory`, to a preimage under `P.ι`.

/-- For a property closed under duals, the pivotal isomorphism of the full monoidal subcategory is
the ambient one. -/
@[simp↓]
theorem pivotalIsoApp_hom_hom (X : P.FullSubcategory) :
    (pivotalIsoApp X).hom.hom = (pivotalIsoApp X.obj).hom := by
  have h := P.ι.map_pivotalIsoApp_hom_comp_mapRightDualIso_hom X
  rw [ι_mapRightDualIso, ι_mapRightDualIso, Iso.refl_hom, Iso.refl_hom] at h
  -- The first two steps use that `(Xᘁᘁ).obj` is `X.objᘁᘁ` by definition (`rightDual_obj`).
  calc
    (pivotalIsoApp X).hom.hom = (pivotalIsoApp X).hom.hom ≫ 𝟙 X.objᘁᘁ := (Category.comp_id _).symm
    _ = (pivotalIsoApp X.obj).hom ≫ (𝟙 X.objᘁ)ᘁ := h
    _ = (pivotalIsoApp X.obj).hom := by rw [rightAdjointMate_id, Category.comp_id]

/-- For a property closed under duals, the inverse of the pivotal isomorphism of the full monoidal
subcategory is the ambient one. -/
@[simp↓]
theorem pivotalIsoApp_inv_hom (X : P.FullSubcategory) :
    (pivotalIsoApp X).inv.hom = (pivotalIsoApp X.obj).inv := by
  -- The two isomorphisms have the same type because `(Xᘁᘁ).obj` is `X.objᘁᘁ` by definition.
  have h : P.ι.mapIso (pivotalIsoApp X) = pivotalIsoApp X.obj := Iso.ext (pivotalIsoApp_hom_hom X)
  exact congrArg Iso.inv h

end Ambient

end CategoryTheory.ObjectProperty
