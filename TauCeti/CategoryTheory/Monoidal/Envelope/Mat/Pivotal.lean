/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Transformation
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Extension

/-!
# The pivotal structure of the matrix category

Let `C` be a pivotal category that is monoidal preadditive, that is, its tensor product is additive
in both variables. Then the matrix category `Mat_ C` is pivotal. The pivotal isomorphism of a finite
family is the diagonal matrix of the pivotal isomorphisms of its terms. The embedding of `C` is
pivotal, and the trace of a matrix is the sum of the traces of its diagonal entries. So `Mat_ C` is
spherical if `C` is.

Together with the pivotal structure of the idempotent completion, this gives the pivotal structure
of the additive and idempotent envelope `Karoubi (Mat_ C)`.

## Main declarations

* `CategoryTheory.Mat_.instPivotalCategory`: the pivotal structure, with components
  `CategoryTheory.Mat_.pivotalIsoApp_eq` and diagonal entries
  `CategoryTheory.Mat_.pivotalIsoApp_hom_apply_self`,
  `CategoryTheory.Mat_.pivotalIsoApp_inv_apply_self`.
* `CategoryTheory.Mat_.isPivotal_embedding`: the embedding of `C` is pivotal.
* `CategoryTheory.Mat_.leftTrace_apply`, `CategoryTheory.Mat_.rightTrace_apply`: the traces.
* `CategoryTheory.Mat_.instSphericalCategory`: the matrix category of a spherical category is
  spherical.
* `CategoryTheory.Mat_.trace_apply`, `CategoryTheory.Mat_.quantumDim_apply`: the trace and the
  quantum dimension.
-/

public section

namespace CategoryTheory.Mat_

open MonoidalCategory ExactPairing Limits TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

section Pivotal

variable [RigidCategory C] [PivotalCategory C]

/-- The diagonal matrix of the pivotal isomorphisms of the terms of a family. -/
private noncomputable def doubleDualIso (M : Mat_ C) : M ≅ ((Mᘁ : Mat_ C)ᘁ : Mat_ C) :=
  isoOfEquiv (N := ((Mᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl M.ι) fun i ↦ pivotalIsoApp (M.X i)

private theorem doubleDualIso_naturality {M N : Mat_ C} (f : M ⟶ N) :
    f ≫ (doubleDualIso N).hom = (doubleDualIso M).hom ≫ fᘁᘁ := by
  rw [← Iso.eq_comp_inv, Category.assoc]
  ext i j
  -- The entry of `Mᘁᘁ` at `i` is `(M.X i)ᘁᘁ` by definition (`Mat_.rightDual_X`). It types the
  -- diagonal entries, so the formulas for composites with diagonal matrices are applied as terms.
  refine Eq.trans ?_ (isoOfEquiv_hom_comp_apply (N := ((Mᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl M.ι)
    (fun i ↦ pivotalIsoApp (M.X i)) _ i j).symm
  refine Eq.trans ?_ (congrArg (fun g ↦ (pivotalIsoApp (M.X i)).hom ≫ g)
    (comp_isoOfEquiv_inv_apply (N := ((Nᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl N.ι)
      (fun j ↦ pivotalIsoApp (N.X j)) _ _ j)).symm
  simp [TauCeti.rightAdjointMate_rightAdjointMate]

/-- The pivotal isomorphisms of the families, as a natural isomorphism. -/
private noncomputable def doubleDualNatIso : 𝟭 (Mat_ C) ≅ doubleRightDualFunctor (Mat_ C) :=
  NatIso.ofComponents doubleDualIso fun f ↦ doubleDualIso_naturality f

/-- At a one-term family the diagonal matrix is the image of the pivotal isomorphism of its term. -/
private theorem doubleDualIso_embedding_obj (X : C) :
    (doubleDualIso ((embedding C).obj X)).hom =
      (embedding C).map (pivotalIsoApp X).hom ≫ ((embedding C).mapDoubleRightDualIso X).hom := by
  ext i j
  -- The double dual of the one-term family on `X` is the one-term family on `Xᘁᘁ` by definition
  -- (`Mat_.rightDual_embedding_obj`). It types both matrices, so rewriting does not apply.
  refine Eq.trans ?_ (comp_apply _ _ _ _).symm
  refine Eq.trans ?_ (Fintype.sum_subsingleton _ PUnit.unit).symm
  refine Eq.trans ?_ (congrArg (fun g ↦ (pivotalIsoApp X).hom ≫ g)
    (mapDoubleRightDualIso_embedding_hom_apply X PUnit.unit j)).symm
  rcases i with ⟨⟩
  rcases j with ⟨⟩
  exact (isoOfEquiv_hom_apply_self (M := (embedding C).obj X)
    (N := ((((embedding C).obj X)ᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl _)
    (fun _ ↦ pivotalIsoApp X) PUnit.unit).trans (Category.comp_id _).symm

/-- **The matrix category of a pivotal monoidal preadditive category is pivotal.** The pivotal
isomorphism of a family is the diagonal matrix of those of its terms, see
`Mat_.pivotalIsoApp_eq`. -/
@[no_expose]
noncomputable instance instPivotalCategory : PivotalCategory (Mat_ C) where
  pivotalIso := doubleDualNatIso
  pivotalIso_isMonoidal := (NatTrans.isMonoidal_whiskerLeft_embedding_iff _).1 <|
    (embedding C).isMonoidal_whiskerLeft_of_app_obj _ doubleDualIso_embedding_obj

/-- The pivotal isomorphism of a family is the diagonal matrix of those of its terms. -/
theorem pivotalIsoApp_eq (M : Mat_ C) : pivotalIsoApp M =
    isoOfEquiv (N := ((Mᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl M.ι) fun i ↦ pivotalIsoApp (M.X i) :=
  Iso.ext (pivotalIso_hom_app M).symm

/-- The diagonal entries of the pivotal isomorphism of a family are the pivotal isomorphisms of its
terms. -/
@[simp]
theorem pivotalIsoApp_hom_apply_self (M : Mat_ C) (i : M.ι) :
    (pivotalIsoApp M).hom i i = (pivotalIsoApp (M.X i)).hom := by
  rw [pivotalIsoApp_eq]
  -- The entry of `Mᘁᘁ` at `i` is `(M.X i)ᘁᘁ` by definition.
  exact isoOfEquiv_hom_apply_self (N := ((Mᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl M.ι) _ i

/-- The diagonal entries of the inverse pivotal isomorphism of a family are the inverse pivotal
isomorphisms of its terms. -/
@[simp]
theorem pivotalIsoApp_inv_apply_self (M : Mat_ C) (i : M.ι) :
    (pivotalIsoApp M).inv i i = (pivotalIsoApp (M.X i)).inv := by
  rw [pivotalIsoApp_eq]
  -- The entry of `Mᘁᘁ` at `i` is `(M.X i)ᘁᘁ` by definition.
  exact isoOfEquiv_inv_apply_self (N := ((Mᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl M.ι) _ i

/-- The embedding of a pivotal monoidal preadditive category in its matrix category is pivotal. -/
instance isPivotal_embedding : (embedding C).IsPivotal :=
  Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.2 fun X ↦
    (doubleDualIso_embedding_obj X).symm.trans
      (congrArg Iso.hom (pivotalIsoApp_eq ((embedding C).obj X)).symm)

/-- **The left trace of a matrix** is the sum of the left traces of its diagonal entries. -/
@[simp]
theorem leftTrace_apply {M : Mat_ C} (f : M ⟶ M) (u v : (𝟙_ (Mat_ C)).ι) :
    leftTrace f u v = ∑ i, leftTrace (f i i) := by
  rw [← leftTrace_conj M.isoBiproductEmbedding, leftTrace_biproduct, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Category.assoc, Category.assoc, ← Category.assoc, ι_isoBiproductEmbedding_inv_comp_hom_π]
  -- The trace formula of the embedding is an equality of matrices; take its entry at `u` and `v`.
  exact (congrFun (congrFun ((embedding C).leftTrace_map (f i i)) u) v).trans
    (embedding_ε_comp_map_comp_η_apply _ u v)

/-- **The right trace of a matrix** is the sum of the right traces of its diagonal entries. -/
@[simp]
theorem rightTrace_apply {M : Mat_ C} (f : M ⟶ M) (u v : (𝟙_ (Mat_ C)).ι) :
    rightTrace f u v = ∑ i, rightTrace (f i i) := by
  rw [← rightTrace_conj M.isoBiproductEmbedding, rightTrace_biproduct, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Category.assoc, Category.assoc, ← Category.assoc, ι_isoBiproductEmbedding_inv_comp_hom_π]
  -- The trace formula of the embedding is an equality of matrices; take its entry at `u` and `v`.
  exact (congrFun (congrFun ((embedding C).rightTrace_map (f i i)) u) v).trans
    (embedding_ε_comp_map_comp_η_apply _ u v)

/-- The left dimension of a family is the sum of the left dimensions of its terms. -/
@[simp]
theorem leftDim_apply (M : Mat_ C) (u v : (𝟙_ (Mat_ C)).ι) :
    leftDim M u v = ∑ i, leftDim (M.X i) := by
  simp [← leftTrace_id]

/-- The right dimension of a family is the sum of the right dimensions of its terms. -/
@[simp]
theorem rightDim_apply (M : Mat_ C) (u v : (𝟙_ (Mat_ C)).ι) :
    rightDim M u v = ∑ i, rightDim (M.X i) := by
  simp [← rightTrace_id]

variable [SphericalCategory C]

/-- **The matrix category of a spherical monoidal preadditive category is spherical.** -/
instance instSphericalCategory : SphericalCategory (Mat_ C) where
  leftTrace_eq_rightTrace f := by
    ext u v
    simp only [leftTrace_apply, rightTrace_apply, SphericalCategory.leftTrace_eq_rightTrace]

/-- **The trace of a matrix** is the sum of the traces of its diagonal entries. -/
@[simp]
theorem trace_apply {M : Mat_ C} (f : M ⟶ M) (u v : (𝟙_ (Mat_ C)).ι) :
    trace f u v = ∑ i, trace (f i i) := by
  simp only [trace_eq_leftTrace, leftTrace_apply]

/-- The quantum dimension of a family is the sum of the quantum dimensions of its terms. -/
@[simp]
theorem quantumDim_apply (M : Mat_ C) (u v : (𝟙_ (Mat_ C)).ι) :
    quantumDim M u v = ∑ i, quantumDim (M.X i) := by
  simp only [quantumDim_eq_leftDim, leftDim_apply]

end Pivotal

end CategoryTheory.Mat_
