/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Mat

/-!
# Extending dagger functors to finite orthogonal sums

The biproducts chosen by a preadditive category need not have adjoint inclusions and
projections. Consequently the ordinary matrix extension of a dagger functor need not
preserve daggers. We transport `CategoryTheory.Functor.liftToBiproducts` to orthogonal
sums using `CategoryTheory.Functor.copyObj`.

The resulting `CategoryTheory.Functor.liftToOrthogonalBiproducts` preserves daggers and
linearity. On singleton families its comparison with the original functor is unitary.
This gives the additive step of the universal property of finite unitary completion.
-/

public section

noncomputable section

open TauCeti CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  [DaggerCategory D] [HasFiniteOrthogonalBiproducts D] (F : C ⥤ D) [F.Additive]

attribute [local instance] HasFiniteOrthogonalBiproducts.hasFiniteBiproducts

open HasOrthogonalBiproduct

private def orthogonalSumIso (M : Mat_ C) :
    F.liftToBiproducts.obj M ≅ (limitBicone fun i => F.obj (M.X i)).bicone.pt :=
  F.liftToBiproductsObjIso M ≪≫ (biproduct.uniqueUpToIso _
    (limitBicone fun i => F.obj (M.X i)).isBilimit).symm

/-- Extend an additive functor to matrices by taking orthogonal sums of the images
of the summands. -/
def liftToOrthogonalBiproducts : Mat_ C ⥤ D :=
  F.liftToBiproducts.copyObj (fun M => (limitBicone fun i => F.obj (M.X i)).bicone.pt)
    (orthogonalSumIso F)

private def liftIso : F.liftToBiproducts ≅ F.liftToOrthogonalBiproducts :=
  F.liftToBiproducts.isoCopyObj _ (orthogonalSumIso F)

instance : F.liftToOrthogonalBiproducts.Additive :=
  additive_of_iso (liftIso F)

instance {R : Type*} [Semiring R] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    [F.Linear R] : F.liftToOrthogonalBiproducts.Linear R :=
  linear_of_iso R (liftIso F)

/-- The comparison from the orthogonal sum to the ordinary biproduct. Its projections
and inverse inclusions are adjoints even if the ordinary biproduct is not orthogonal. -/
def liftToOrthogonalBiproductsObjIso (M : Mat_ C) :
    F.liftToOrthogonalBiproducts.obj M ≅ ⨁ fun i => F.obj (M.X i) :=
  (liftIso F).symm.app M ≪≫ F.liftToBiproductsObjIso M

/-- The orthogonal extension acts entrywise under the biproduct comparisons. -/
@[reassoc (attr := simp)]
theorem liftToOrthogonalBiproducts_map {M N : Mat_ C} (f : M ⟶ N) :
    (F.liftToOrthogonalBiproductsObjIso M).inv ≫ F.liftToOrthogonalBiproducts.map f ≫
      (F.liftToOrthogonalBiproductsObjIso N).hom =
        biproduct.matrix (fun i j => F.map (f i j)) := by
  simp only [liftToOrthogonalBiproductsObjIso, Iso.trans_inv, Iso.trans_hom, Iso.app_inv,
    Iso.app_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc, (liftIso F).inv.naturality_assoc,
    Iso.hom_inv_id_app_assoc, liftToBiproducts_map]

-- This definitional equation lets simp normalize the implicit endpoints of both legs.
private theorem liftToOrthogonalBiproducts_obj (M : Mat_ C) :
    F.liftToOrthogonalBiproducts.obj M =
      (limitBicone fun k => F.obj (M.X k)).bicone.pt := rfl

private theorem liftToOrthogonalBiproductsObjIso_legs (M : Mat_ C) (i : M.ι) :
    (F.liftToOrthogonalBiproductsObjIso M).hom ≫ biproduct.π _ i =
      (limitBicone fun k => F.obj (M.X k)).bicone.π i ∧
    biproduct.ι _ i ≫ (F.liftToOrthogonalBiproductsObjIso M).inv =
      (limitBicone fun k => F.obj (M.X k)).bicone.ι i := by
  have happ : (liftIso F).symm.app M = (orthogonalSumIso F M).symm := by
    apply Iso.ext
    rw [Iso.app_hom, Iso.symm_hom, Iso.symm_hom, liftIso, isoCopyObj_inv_app]
  simp only [liftToOrthogonalBiproductsObjIso, happ, liftToOrthogonalBiproducts_obj,
    orthogonalSumIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id_assoc, biproduct.uniqueUpToIso_hom,
    biproduct.uniqueUpToIso_inv, biproduct.lift_π, biproduct.ι_desc, and_self]

-- Simplify the adjoint legs before dagger_comp distributes over the comparison.
/-- The projections onto the summands of the orthogonal extension have the inclusions
as their daggers. -/
@[simp↓]
theorem dagger_liftToOrthogonalBiproductsObjIso_hom_π (M : Mat_ C) (i : M.ι) :
    dagger ((F.liftToOrthogonalBiproductsObjIso M).hom ≫ biproduct.π _ i) =
      biproduct.ι _ i ≫ (F.liftToOrthogonalBiproductsObjIso M).inv := by
  obtain ⟨hπ, hι⟩ := liftToOrthogonalBiproductsObjIso_legs F M i
  rw [hπ, hι]
  exact (isOrthogonal_limitBicone (fun k => F.obj (M.X k))).dagger_π i

/-- The inclusions of the summands of the orthogonal extension have the projections
as their daggers. -/
@[simp↓]
theorem dagger_ι_liftToOrthogonalBiproductsObjIso_inv (M : Mat_ C) (i : M.ι) :
    dagger (biproduct.ι _ i ≫ (F.liftToOrthogonalBiproductsObjIso M).inv) =
      (F.liftToOrthogonalBiproductsObjIso M).hom ≫ biproduct.π _ i := by
  rw [← dagger_liftToOrthogonalBiproductsObjIso_hom_π, dagger_dagger]

/-- Restriction of the orthogonal extension to singleton matrices recovers `F`. -/
def embeddingLiftToOrthogonalBiproductsIso :
    Mat_.embedding C ⋙ F.liftToOrthogonalBiproducts ≅ F :=
  isoWhiskerLeft _ (liftIso F).symm ≪≫ F.embeddingLiftToBiproductsIso

/-- On a singleton family the comparison is the sole projection. -/
@[simp]
theorem embeddingLiftToOrthogonalBiproductsIso_hom_app (X : C) :
    F.embeddingLiftToOrthogonalBiproductsIso.hom.app X =
      (F.liftToOrthogonalBiproductsObjIso ((Mat_.embedding C).obj X)).hom ≫
        biproduct.π _ default := by
  simp only [embeddingLiftToOrthogonalBiproductsIso, liftToOrthogonalBiproductsObjIso,
    Iso.trans_hom, NatTrans.comp_app, embeddingLiftToBiproductsIso_hom_app,
    isoWhiskerLeft_hom, Iso.symm_hom, whiskerLeft_app, Iso.app_hom]
  exact (Category.assoc _ _ _).symm

/-- On a singleton family the inverse comparison is the sole inclusion. -/
@[simp]
theorem embeddingLiftToOrthogonalBiproductsIso_inv_app (X : C) :
    F.embeddingLiftToOrthogonalBiproductsIso.inv.app X =
      biproduct.ι _ default ≫ (F.liftToOrthogonalBiproductsObjIso
        ((Mat_.embedding C).obj X)).inv := by
  simp only [embeddingLiftToOrthogonalBiproductsIso, liftToOrthogonalBiproductsObjIso,
    Iso.trans_inv, NatTrans.comp_app, embeddingLiftToBiproductsIso_inv_app,
    isoWhiskerLeft_inv, Iso.symm_inv, whiskerLeft_app, Iso.app_inv]
  exact Category.assoc _ _ _

/-- The comparison of the extension with `F` is unitary. -/
theorem isUnitary_embeddingLiftToOrthogonalBiproductsIso_hom_app (X : C) :
    IsUnitary (F.embeddingLiftToOrthogonalBiproductsIso.hom.app X) := by
  apply (F.embeddingLiftToOrthogonalBiproductsIso.app X).isUnitary_hom_iff.mpr
  rw [Iso.app_hom, Iso.app_inv, embeddingLiftToOrthogonalBiproductsIso_hom_app,
    embeddingLiftToOrthogonalBiproductsIso_inv_app]
  exact F.dagger_liftToOrthogonalBiproductsObjIso_hom_π _ default

variable [DaggerCategory C] [DaggerPreadditive C] [F.PreservesDagger]

/-- Taking orthogonal sums extends a dagger functor to a dagger functor. -/
instance : F.liftToOrthogonalBiproducts.PreservesDagger where
  map_dagger {M N} f := by
    apply (cancel_epi (F.liftToOrthogonalBiproductsObjIso N).inv).1
    apply (cancel_mono (F.liftToOrthogonalBiproductsObjIso M).hom).1
    refine biproduct.hom_ext _ _ fun i => biproduct.hom_ext' _ _ fun j => ?_
    simp only [Category.assoc, liftToOrthogonalBiproducts_map_assoc, biproduct.matrix_π,
      biproduct.ι_desc, Mat_.dagger_apply, F.map_dagger]
    rw [← Category.assoc, ← F.dagger_liftToOrthogonalBiproductsObjIso_hom_π N j,
      ← F.dagger_ι_liftToOrthogonalBiproductsObjIso_inv M i, ← dagger_comp, ← dagger_comp]
    simp only [Category.assoc, liftToOrthogonalBiproducts_map_assoc, biproduct.matrix_π,
      biproduct.ι_desc]

end CategoryTheory.Functor
