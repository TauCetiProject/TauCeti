/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic
public import TauCeti.CategoryTheory.Preadditive.Mat.Components
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.WhiskerEquiv

/-!
# The monoidal extension of a functor to the matrix category

Let `C` be a monoidal preadditive category and let `E` be a monoidal preadditive category with
finite biproducts. A strong monoidal additive functor `F : C ⥤ E` extends to the matrix category
`Mat_ C` by taking biproducts (`CategoryTheory.Functor.liftToBiproducts`). This file gives the
extension a strong monoidal structure for the Kronecker tensor product of `Mat_ C`
(`CategoryTheory.Mat_.instMonoidalCategory`). Its tensorator is the distributivity isomorphism
`(⨁ F Xᵢ) ⊗ (⨁ F Yⱼ) ≅ ⨁ F (Xᵢ ⊗ Yⱼ)`, whose entries are the tensorators of `F`.

## Main declarations

* `CategoryTheory.Functor.liftToBiproductsMonoidal`: the strong monoidal structure.
* `CategoryTheory.Functor.liftToBiproducts_ε_comp_π`,
  `CategoryTheory.Functor.liftToBiproducts_μ_comp_π`: its unit and its tensorator, in terms of the
  projections `CategoryTheory.Functor.liftToBiproductsπ` to the summands.
* `CategoryTheory.Mat_.isMonoidal_ext_hom`: monoidal uniqueness from one-term families.
* The isomorphism `CategoryTheory.Functor.embeddingLiftToBiproductsIso`, which restricts the
  extension to one-term families, is monoidal.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Functor

variable {C E : Type*} [Category* C] [Preadditive C] [Category* E] [Preadditive E]
  [HasFiniteBiproducts E] (F : C ⥤ E) [F.Additive]

variable [MonoidalCategory C]

private theorem map_associator_hom_comp_π (X Y Z : Mat_ C) (i : X.ι) (j : Y.ι) (k : Z.ι) :
    F.liftToBiproducts.map (α_ X Y Z).hom ≫ F.liftToBiproductsπ (X ⊗ Y ⊗ Z) (i, j, k) =
      F.liftToBiproductsπ ((X ⊗ Y) ⊗ Z) ((i, j), k) ≫
        F.map (α_ (X.X i) (Y.X j) (Z.X k)).hom :=
  F.liftToBiproducts_map_isoOfEquiv_hom_comp_π (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z)
    (Equiv.prodAssoc X.ι Y.ι Z.ι) (fun p ↦ α_ (X.X p.1.1) (Y.X p.1.2) (Z.X p.2)) ((i, j), k)

private theorem map_leftUnitor_hom_comp_π (X : Mat_ C) (i : X.ι) :
    F.liftToBiproducts.map (λ_ X).hom ≫ F.liftToBiproductsπ X i =
      F.liftToBiproductsπ (𝟙_ (Mat_ C) ⊗ X) (PUnit.unit, i) ≫ F.map (λ_ (X.X i)).hom :=
  F.liftToBiproducts_map_isoOfEquiv_hom_comp_π (X := 𝟙_ _ ⊗ X) (Y := X)
    (Equiv.punitProd X.ι) (fun p ↦ λ_ (X.X p.2)) (PUnit.unit, i)

private theorem map_rightUnitor_hom_comp_π (X : Mat_ C) (i : X.ι) :
    F.liftToBiproducts.map (ρ_ X).hom ≫ F.liftToBiproductsπ X i =
      F.liftToBiproductsπ (X ⊗ 𝟙_ (Mat_ C)) (i, PUnit.unit) ≫ F.map (ρ_ (X.X i)).hom :=
  F.liftToBiproducts_map_isoOfEquiv_hom_comp_π (X := X ⊗ 𝟙_ _) (Y := X)
    (Equiv.prodPUnit X.ι) (fun p ↦ ρ_ (X.X p.1)) (i, PUnit.unit)

private theorem map_embeddingTensorIso_hom_comp_π (X Y : C) :
    F.liftToBiproducts.map (Mat_.embeddingTensorIso X Y).hom ≫
        F.liftToBiproductsπ ((Mat_.embedding C).obj (X ⊗ Y)) PUnit.unit =
      F.liftToBiproductsπ ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y)
        (PUnit.unit, PUnit.unit) := by
  -- The tensor product of two one-term families is a one-term family, over `PUnit × PUnit`.
  let _ : Unique ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y).ι :=
    { default := (PUnit.unit, PUnit.unit), uniq := fun _ ↦ rfl }
  have h : F.map ((Mat_.embeddingTensorIso X Y).hom (PUnit.unit, PUnit.unit) PUnit.unit) =
      𝟙 (F.obj (X ⊗ Y)) :=
    (congrArg F.map (Mat_.embeddingTensorIso_hom_apply X Y _ _)).trans (F.map_id _)
  refine (F.liftToBiproducts_map_comp_π (Mat_.embeddingTensorIso X Y).hom PUnit.unit).trans ?_
  refine (Fintype.sum_unique _).trans ?_
  exact (congrArg (F.liftToBiproductsπ _ _ ≫ ·) h).trans (Category.comp_id _)

/-! ### The tensorator and the unit -/

variable [MonoidalCategory E] [F.Monoidal]

/-- The unit of the extension. -/
private def unitIso : 𝟙_ E ≅ F.liftToBiproducts.obj (𝟙_ (Mat_ C)) :=
  Monoidal.εIso F ≪≫ F.embeddingLiftToBiproductsIso.symm.app (𝟙_ C)

private theorem unitIso_hom_comp_π :
    F.unitIso.hom ≫ F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit = LaxMonoidal.ε F := by
  have h : (LaxMonoidal.ε F ≫ F.embeddingLiftToBiproductsIso.inv.app (𝟙_ C)) ≫
      F.embeddingLiftToBiproductsIso.hom.app (𝟙_ C) = LaxMonoidal.ε F := by
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  simp only [embeddingLiftToBiproductsIso_hom_app, liftToBiproductsObjIso_hom_comp_π] at h
  -- `𝟙_ (Mat_ C)` is by definition the one-term family on `𝟙_ C`.
  exact h

variable [MonoidalPreadditive E]

/-- The tensorator of the extension: the tensor product distributes over the two biproducts, the
iterated biproduct is a biproduct over pairs, and the terms are compared by the tensorator of the
functor. -/
private def tensorIso (X Y : Mat_ C) :
    F.liftToBiproducts.obj X ⊗ F.liftToBiproducts.obj Y ≅ F.liftToBiproducts.obj (X ⊗ Y) :=
  (F.liftToBiproductsObjIso X ⊗ᵢ F.liftToBiproductsObjIso Y) ≪≫
    rightDistributor _ _ ≪≫ biproduct.mapIso (fun _ ↦ leftDistributor _ _) ≪≫
    biproductBiproductIso _ (fun i j ↦ F.obj (X.X i) ⊗ F.obj (Y.X j)) ≪≫
    biproduct.whiskerEquiv (g := fun p ↦ F.obj ((X ⊗ Y).X p)) (Equiv.sigmaEquivProd X.ι Y.ι)
      (fun p ↦ (Monoidal.μIso F (X.X p.1) (Y.X p.2)).symm) ≪≫
    (F.liftToBiproductsObjIso (X ⊗ Y)).symm

@[reassoc]
private theorem tensorIso_hom_comp_π (X Y : Mat_ C) (p : X.ι × Y.ι) :
    (F.tensorIso X Y).hom ≫ F.liftToBiproductsπ (X ⊗ Y) p =
      (F.liftToBiproductsπ X p.1 ⊗ₘ F.liftToBiproductsπ Y p.2) ≫
        LaxMonoidal.μ F (X.X p.1) (Y.X p.2) := by
  obtain ⟨i, j⟩ := p
  have h : (biproduct.whiskerEquiv (g := fun p ↦ F.obj ((X ⊗ Y).X p)) (Equiv.sigmaEquivProd X.ι Y.ι)
      (fun p ↦ (Monoidal.μIso F (X.X p.1) (Y.X p.2)).symm)).hom ≫ biproduct.π _ (i, j) =
        biproduct.π _ (⟨i, j⟩ : Σ _ : X.ι, Y.ι) ≫ LaxMonoidal.μ F (X.X i) (Y.X j) :=
    biproduct.whiskerEquiv_hom_comp_π _ _ (⟨i, j⟩ : Σ _ : X.ι, Y.ι)
  simp only [tensorIso, ← liftToBiproductsObjIso_hom_comp_π, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [h]
  simp [biproductBiproductIso, tensorHom_def, whisker_exchange_assoc]

/-! ### The monoidal structure -/

private theorem map_tensorHom_map_comp_tensorIso_hom {X X' Y Y' : Mat_ C} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (F.liftToBiproducts.map f ⊗ₘ F.liftToBiproducts.map g) ≫ (F.tensorIso X' Y').hom =
      (F.tensorIso X Y).hom ≫ F.liftToBiproducts.map (f ⊗ₘ g) := by
  refine liftToBiproducts_hom_ext fun q ↦ ?_
  -- Both sides are sums over pairs of indices.
  simp only [Category.assoc, tensorIso_hom_comp_π, tensorIso_hom_comp_π_assoc,
    liftToBiproducts_map_comp_π, tensorHom_comp_tensorHom_assoc, Preadditive.comp_sum]
  simp only [sum_tensor, tensor_sum, Preadditive.sum_comp]
  refine Eq.trans ?_ (Fintype.sum_prod_type_right (α₁ := X.ι) (α₂ := Y.ι) _).symm
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  -- The terms agree by naturality of the tensorator of `F`.
  simp only [← tensorHom_comp_tensorHom, Category.assoc, LaxMonoidal.μ_natural]
  dsimp only [Mat_.tensorObj_X, Mat_.tensorHom_apply]

private theorem tensorIso_hom_associativity (X Y Z : Mat_ C) :
    (F.tensorIso X Y).hom ▷ F.liftToBiproducts.obj Z ≫ (F.tensorIso (X ⊗ Y) Z).hom ≫
        F.liftToBiproducts.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ F.liftToBiproducts.obj X ◁ (F.tensorIso Y Z).hom ≫
        (F.tensorIso X (Y ⊗ Z)).hom := by
  refine liftToBiproducts_hom_ext fun ⟨i, j, k⟩ ↦ ?_
  have h1 := F.tensorIso_hom_comp_π X Y (i, j)
  have h2 := F.tensorIso_hom_comp_π Y Z (j, k)
  have h3 := F.tensorIso_hom_comp_π (X ⊗ Y) Z ((i, j), k)
  have h4 := F.tensorIso_hom_comp_π X (Y ⊗ Z) (i, j, k)
  dsimp only at h1 h2 h3 h4
  -- Move the projections to the left, through the tensorators.
  simp only [Category.assoc, map_associator_hom_comp_π, reassoc_of% h3, h4,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, h1, h2]
  -- What remains is the associativity of the tensorator of `F`.
  simp only [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc]
  rw [← associator_naturality_assoc]
  exact congrArg _ (LaxMonoidal.associativity F (X.X i) (Y.X j) (Z.X k))

private theorem tensorIso_hom_left_unitality (X : Mat_ C) :
    (λ_ (F.liftToBiproducts.obj X)).hom = F.unitIso.hom ▷ F.liftToBiproducts.obj X ≫
      (F.tensorIso (𝟙_ (Mat_ C)) X).hom ≫ F.liftToBiproducts.map (λ_ X).hom := by
  refine liftToBiproducts_hom_ext fun i ↦ ?_
  have h := F.tensorIso_hom_comp_π (𝟙_ (Mat_ C)) X (PUnit.unit, i)
  dsimp only at h
  simp only [Category.assoc, map_leftUnitor_hom_comp_π, reassoc_of% h,
    whiskerRight_comp_tensorHom_assoc, unitIso_hom_comp_π]
  rw [← leftUnitor_naturality, LaxMonoidal.left_unitality F (X.X i), tensorHom_def'_assoc]
  dsimp only [Mat_.tensorUnit_X]

private theorem tensorIso_hom_right_unitality (X : Mat_ C) :
    (ρ_ (F.liftToBiproducts.obj X)).hom = F.liftToBiproducts.obj X ◁ F.unitIso.hom ≫
      (F.tensorIso X (𝟙_ (Mat_ C))).hom ≫ F.liftToBiproducts.map (ρ_ X).hom := by
  refine liftToBiproducts_hom_ext fun i ↦ ?_
  have h := F.tensorIso_hom_comp_π X (𝟙_ (Mat_ C)) (i, PUnit.unit)
  dsimp only at h
  simp only [Category.assoc, map_rightUnitor_hom_comp_π, reassoc_of% h,
    whiskerLeft_comp_tensorHom_assoc, unitIso_hom_comp_π]
  rw [← rightUnitor_naturality, LaxMonoidal.right_unitality F (X.X i), tensorHom_def_assoc]
  dsimp only [Mat_.tensorUnit_X]

variable [MonoidalPreadditive C]

/-- **The extension of a strong monoidal additive functor to the matrix category is strong
monoidal**, for the Kronecker tensor product. -/
@[no_expose]
instance liftToBiproductsMonoidal : F.liftToBiproducts.Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := unitIso F
      μIso := tensorIso F
      μIso_hom_natural_left := fun f X' ↦ by
        have h := F.map_tensorHom_map_comp_tensorIso_hom f (𝟙 X')
        rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
      μIso_hom_natural_right := fun X' f ↦ by
        have h := F.map_tensorHom_map_comp_tensorIso_hom (𝟙 X') f
        rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
      associativity := tensorIso_hom_associativity F
      left_unitality := tensorIso_hom_left_unitality F
      right_unitality := tensorIso_hom_right_unitality F }

/-- The unit of the extension, followed by the only projection, is the unit of the functor. -/
@[reassoc (attr := simp)]
theorem liftToBiproducts_ε_comp_π :
    LaxMonoidal.ε F.liftToBiproducts ≫ F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit =
      LaxMonoidal.ε F :=
  F.unitIso_hom_comp_π

/-- The components of the tensorator of the extension are the tensorators of the functor. -/
@[reassoc (attr := simp)]
theorem liftToBiproducts_μ_comp_π (X Y : Mat_ C) (p : X.ι × Y.ι) :
    LaxMonoidal.μ F.liftToBiproducts X Y ≫ F.liftToBiproductsπ (X ⊗ Y) p =
      (F.liftToBiproductsπ X p.1 ⊗ₘ F.liftToBiproductsπ Y p.2) ≫
        LaxMonoidal.μ F (X.X p.1) (Y.X p.2) :=
  F.tensorIso_hom_comp_π X Y p

/-- The restriction of the extension to one-term families is the functor, as a monoidal functor. -/
instance : NatTrans.IsMonoidal F.embeddingLiftToBiproductsIso.hom where
  unit := by
    have h : (LaxMonoidal.ε F.liftToBiproducts ≫ F.liftToBiproducts.map (𝟙 (𝟙_ (Mat_ C)))) ≫
        F.liftToBiproductsπ (𝟙_ (Mat_ C)) PUnit.unit = LaxMonoidal.ε F := by simp
    simp only [LaxMonoidal.comp_ε, Mat_.embedding_ε, embeddingLiftToBiproductsIso_hom_app,
      liftToBiproductsObjIso_hom_comp_π]
    -- `(Mat_.embedding C).obj (𝟙_ C)` is by definition `𝟙_ (Mat_ C)`.
    exact h
  tensor X Y := by
    have h : (LaxMonoidal.μ F.liftToBiproducts ((Mat_.embedding C).obj X)
        ((Mat_.embedding C).obj Y) ≫ F.liftToBiproducts.map (Mat_.embeddingTensorIso X Y).hom) ≫
          F.liftToBiproductsπ ((Mat_.embedding C).obj (X ⊗ Y)) PUnit.unit =
        (F.liftToBiproductsπ ((Mat_.embedding C).obj X) PUnit.unit ⊗ₘ
          F.liftToBiproductsπ ((Mat_.embedding C).obj Y) PUnit.unit) ≫ LaxMonoidal.μ F X Y := by
      rw [Category.assoc, map_embeddingTensorIso_hom_comp_π]
      exact F.liftToBiproducts_μ_comp_π ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y)
        (PUnit.unit, PUnit.unit)
    simp only [LaxMonoidal.comp_μ, Mat_.embedding_μ, embeddingLiftToBiproductsIso_hom_app,
      liftToBiproductsObjIso_hom_comp_π]
    -- The values of the composite functor are by definition those of the extension.
    exact h

end CategoryTheory.Functor

/-! ## Monoidal structure on the original matrix lift -/

namespace CategoryTheory.Mat_

universe v u

variable {C E : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  [MonoidalCategory E] [MonoidalPreadditive E]
  (F : C ⥤ E) [F.Additive] [F.Monoidal]

/-- The original matrix lift acquires the strong monoidal structure transported from the
universe-polymorphic biproduct lift. -/
instance instMonoidalLift : (Mat_.lift F).Monoidal :=
  Functor.Monoidal.transport (liftComparison F).symm

/-- The inverse comparison is monoidal by construction of the transported structure. -/
instance isMonoidal_liftComparison_inv :
    NatTrans.IsMonoidal (liftComparison F).symm.hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport (liftComparison F).symm

/-- The comparison with the biproduct lift is a monoidal natural isomorphism. -/
instance isMonoidal_liftComparison_hom :
    NatTrans.IsMonoidal (liftComparison F).hom :=
  Iso.instIsMonoidalInvFunctor (liftComparison F).symm

/-- The unit comparison of the original matrix lift, on its unique family entry. -/
@[reassoc]
theorem lift_ε_comp_π :
    Functor.LaxMonoidal.ε (Mat_.lift F) ≫ liftπ F (𝟙_ (Mat_ C)) PUnit.unit =
      Functor.LaxMonoidal.ε F := by
  simp only [Functor.Monoidal.transport_ε, liftπ, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [Functor.liftToBiproducts_ε_comp_π]

/-- The inverse unit comparison of the original matrix lift. -/
theorem lift_η_eq_π_comp :
    Functor.OplaxMonoidal.η (Mat_.lift F) =
      liftπ F (𝟙_ (Mat_ C)) PUnit.unit ≫ Functor.OplaxMonoidal.η F := by
  rw [Functor.Monoidal.transport_η, liftπ, Iso.symm_inv, Category.assoc]
  congr 1
  apply (cancel_epi (Functor.LaxMonoidal.ε F.liftToBiproducts)).1
  rw [Functor.Monoidal.ε_η, ← Category.assoc,
    Functor.liftToBiproducts_ε_comp_π, Functor.Monoidal.ε_η]

/-- Every finite-family entry of the tensor comparison is the original tensorator. -/
@[reassoc]
theorem lift_μ_comp_π (M N : Mat_ C) (p : M.ι × N.ι) :
    Functor.LaxMonoidal.μ (Mat_.lift F) M N ≫ liftπ F (M ⊗ N) p =
      (liftπ F M p.1 ⊗ₘ liftπ F N p.2) ≫
        Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2) := by
  simp only [Functor.Monoidal.transport_μ, liftπ, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [Functor.liftToBiproducts_μ_comp_π, ← Category.assoc, tensorHom_comp_tensorHom]

/-- Every finite-family projection of the inverse tensor comparison is the original inverse
tensorator. -/
@[reassoc]
theorem lift_δ_comp_tensor_π (M N : Mat_ C) (p : M.ι × N.ι) :
    Functor.OplaxMonoidal.δ (Mat_.lift F) M N ≫
        (liftπ F M p.1 ⊗ₘ liftπ F N p.2) =
      liftπ F (M ⊗ N) p ≫ Functor.OplaxMonoidal.δ F (M.X p.1) (N.X p.2) := by
  apply (cancel_mono (Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2))).1
  rw [Category.assoc, ← lift_μ_comp_π, ← Category.assoc,
    Functor.Monoidal.δ_μ, Category.id_comp, Category.assoc, Functor.Monoidal.δ_μ]
  exact (Category.comp_id _).symm

end CategoryTheory.Mat_


/-! ## Monoidal uniqueness from one-term families -/

namespace CategoryTheory.Mat_

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E]
  [MonoidalCategory E] [MonoidalPreadditive E]
  {F G : Mat_ C ⥤ E} [F.Additive] [F.LaxMonoidal] [G.LaxMonoidal]

private def tensorConditionLeft (τ : F ⟶ G) (P : Mat_ C) :
    F ⋙ (tensoringLeft E).obj (F.obj P) ⟶ (tensoringLeft (Mat_ C)).obj P ⋙ G where
  app Q := Functor.LaxMonoidal.μ F P Q ≫ τ.app (P ⊗ Q)
  naturality Q Q' f := by
    simp only [Functor.comp_map, curriedTensor_obj_map, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, τ.naturality]

private def tensorConditionRight (τ : F ⟶ G) (P : Mat_ C) :
    F ⋙ (tensoringLeft E).obj (F.obj P) ⟶ (tensoringLeft (Mat_ C)).obj P ⋙ G where
  app Q := (τ.app P ⊗ₘ τ.app Q) ≫ Functor.LaxMonoidal.μ G P Q
  naturality Q Q' f := by
    simp only [Functor.comp_map, curriedTensor_obj_map, Category.assoc]
    rw [NatTrans.whiskerLeft_app_tensor_app_assoc, Functor.LaxMonoidal.μ_natural_right]

private def tensorConditionLeftFixed (τ : F ⟶ G) (Y : C) :
    F ⋙ (tensoringRight E).obj (F.obj ((embedding C).obj Y)) ⟶
      (tensoringRight (Mat_ C)).obj ((embedding C).obj Y) ⋙ G where
  app P := (tensorConditionLeft τ P).app ((embedding C).obj Y)
  naturality P P' f := by
    simp only [tensorConditionLeft, Functor.comp_map, Functor.flip_obj_map,
      curriedTensor_map_app, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, τ.naturality]

private def tensorConditionRightFixed (τ : F ⟶ G) (Y : C) :
    F ⋙ (tensoringRight E).obj (F.obj ((embedding C).obj Y)) ⟶
      (tensoringRight (Mat_ C)).obj ((embedding C).obj Y) ⋙ G where
  app P := (tensorConditionRight τ P).app ((embedding C).obj Y)
  naturality P P' f := by
    simp only [tensorConditionRight, Functor.comp_map, Functor.flip_obj_map,
      curriedTensor_map_app, Category.assoc]
    rw [NatTrans.whiskerRight_app_tensor_app_assoc, Functor.LaxMonoidal.μ_natural_left]

private theorem tensor_condition_of_whiskerLeft_embedding (τ : F ⟶ G)
    [NatTrans.IsMonoidal (Functor.whiskerLeft (embedding C) τ)] (P Q : Mat_ C) :
    Functor.LaxMonoidal.μ F P Q ≫ τ.app (P ⊗ Q) =
      (τ.app P ⊗ₘ τ.app Q) ≫ Functor.LaxMonoidal.μ G P Q := by
  suffices tensorConditionLeft τ P = tensorConditionRight τ P by
    exact congrArg (fun t ↦ t.app Q) this
  apply natTrans_ext_on_embedding
  intro Y
  suffices tensorConditionLeftFixed τ Y = tensorConditionRightFixed τ Y by
    exact congrArg (fun t ↦ t.app P) this
  apply natTrans_ext_on_embedding
  intro X
  have h := NatTrans.IsMonoidal.tensor
    (τ := Functor.whiskerLeft (embedding C) τ) X Y
  apply (cancel_mono (G.map (embeddingTensorIso X Y).hom)).1
  dsimp only [tensorConditionLeftFixed, tensorConditionRightFixed, tensorConditionLeft,
    tensorConditionRight]
  rw [Category.assoc, ← τ.naturality]
  simpa [Functor.LaxMonoidal.comp_μ, Category.assoc] using h

/-- A natural transformation between lax monoidal functors on a matrix category is monoidal if
its restriction to one-term families is monoidal. Only the source functor needs to be additive,
and the source and target categories may live in independent universes. -/
theorem isMonoidal_of_whiskerLeft_embedding (τ : F ⟶ G)
    [h : NatTrans.IsMonoidal (Functor.whiskerLeft (embedding C) τ)] :
    NatTrans.IsMonoidal τ where
  unit := by
    -- The restricted unit law, moved across naturality of `τ` at the invertible unit comparison
    -- of the strong monoidal embedding.
    have hu := h.unit
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Functor.whiskerLeft_app,
      Category.assoc, τ.naturality] at hu
    rw [← cancel_mono (G.map (Functor.LaxMonoidal.ε (embedding C))), Category.assoc]
    exact hu
  tensor := tensor_condition_of_whiskerLeft_embedding τ

/-- The universe-polymorphic extension of an isomorphism from one-term families preserves
monoidality. -/
instance isMonoidal_natIsoOfEmbedding_hom [G.Additive]
    (α : embedding C ⋙ F ≅ embedding C ⋙ G) [NatTrans.IsMonoidal α.hom] :
    NatTrans.IsMonoidal (natIsoOfEmbedding α).hom := by
  have h : Functor.whiskerLeft (embedding C) (natIsoOfEmbedding α).hom = α.hom := by
    ext X
    exact natIsoOfEmbedding_hom_app_embedding α X
  let _ : NatTrans.IsMonoidal
      (Functor.whiskerLeft (embedding C) (natIsoOfEmbedding α).hom) := h ▸ inferInstance
  exact isMonoidal_of_whiskerLeft_embedding (natIsoOfEmbedding α).hom

section SameUniverse

variable {E' : Type u₁} [Category.{v₁} E'] [Preadditive E']
  [MonoidalCategory E'] [MonoidalPreadditive E']
  {F' G' : Mat_ C ⥤ E'} [F'.Additive] [F'.LaxMonoidal] [G'.Additive] [G'.LaxMonoidal]

/-- The existing same-universe `Mat_.ext` preserves monoidality. -/
instance isMonoidal_ext_hom [HasFiniteBiproducts E']
    (α : embedding C ⋙ F' ≅ embedding C ⋙ G') [NatTrans.IsMonoidal α.hom] :
    NatTrans.IsMonoidal (ext α).hom := by
  have h : Functor.whiskerLeft (embedding C) (ext α).hom = α.hom := by
    ext X
    exact ext_hom_app_embedding α X
  let _ : NatTrans.IsMonoidal (Functor.whiskerLeft (embedding C) (ext α).hom) :=
    h ▸ inferInstance
  exact isMonoidal_of_whiskerLeft_embedding (ext α).hom

end SameUniverse

end CategoryTheory.Mat_
